#!/usr/bin/env python3
"""Verify blueprint/lean_decls consistency and build a static docs/find/index.html
redirector mapping every Blueprint Lean declaration to its GitHub source line."""

from __future__ import annotations

import glob
import json
import os
import re
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
CHAPTERS_GLOB = str(REPO_ROOT / "blueprint" / "src" / "chapters" / "*.tex")
LEAN_DECLS_PATH = REPO_ROOT / "blueprint" / "lean_decls"
OUT_HTML_PATH = REPO_ROOT / "blueprint" / "web" / "docs" / "find" / "index.html"
GITHUB_REPO = "https://github.com/ditahd/HGM-Project"
GITHUB_BRANCH = "main"

DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|scoped|local)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|inductive|opaque|axiom|instance)\s+([A-Za-z0-9_.'`]+)"
)
NS_RE = re.compile(r"^namespace\s+([A-Za-z0-9_.]+)\s*$")
END_RE = re.compile(r"^end(?:\s+([A-Za-z0-9_.]+))?\s*$")
SEC_RE = re.compile(r"^(?:noncomputable\s+)?section(?:\s+([A-Za-z0-9_.]+))?\s*$")


def parse_tex_decls() -> list[str]:
    seen: set[str] = set()
    ordered: list[str] = []
    for tf in sorted(glob.glob(CHAPTERS_GLOB)):
        txt = Path(tf).read_text(encoding="utf-8")
        for m in re.finditer(r"\\lean\{([^}]+)\}", txt):
            for d in m.group(1).split(","):
                d = d.strip()
                if d and d not in seen:
                    seen.add(d)
                    ordered.append(d)
    return ordered


def index_lean_files() -> dict[str, tuple[str, int]]:
    """Index full declaration names -> (rel_path, 1-based line) across HGM/**/*.lean."""
    decls: dict[str, tuple[str, int]] = {}
    lean_files = sorted(REPO_ROOT.glob("HGM/**/*.lean"))
    for lf in lean_files:
        rel = lf.relative_to(REPO_ROOT).as_posix()
        stack: list[tuple[str, str]] = []  # ("ns"|"sec", name)
        in_block_comment = 0
        for lineno, raw_line in enumerate(lf.read_text(encoding="utf-8").splitlines(), 1):
            line = raw_line
            if in_block_comment > 0:
                in_block_comment += line.count("/-") - line.count("-/")
                if in_block_comment < 0:
                    in_block_comment = 0
                continue
            stripped = line.strip()
            if stripped.startswith("/-"):
                in_block_comment += stripped.count("/-") - stripped.count("-/")
                if in_block_comment < 0:
                    in_block_comment = 0
                continue
            if stripped.startswith("--") or not stripped:
                continue

            m_ns = NS_RE.match(stripped)
            if m_ns:
                stack.append(("ns", m_ns.group(1)))
                continue
            m_sec = SEC_RE.match(stripped)
            if m_sec:
                stack.append(("sec", m_sec.group(1) or ""))
                continue
            m_end = END_RE.match(stripped)
            if m_end:
                end_name = m_end.group(1) or ""
                if stack:
                    if not end_name:
                        stack.pop()
                    else:
                        for i in range(len(stack) - 1, -1, -1):
                            if stack[i][1] == end_name:
                                stack.pop(i)
                                break
                continue

            m_decl = DECL_RE.match(stripped)
            if m_decl:
                name = m_decl.group(2).strip("`")
                ns_parts = [n for kind, n in stack if kind == "ns" and n]
                full = ".".join(ns_parts + [name]) if ns_parts else name
                decls.setdefault(full, (rel, lineno))
                # Also index with single leading namespace stripped for `_root_.` declarations
                if name.startswith("_root_."):
                    decls.setdefault(name[len("_root_.") :], (rel, lineno))
    return decls


def main() -> int:
    tex_decls = parse_tex_decls()
    file_decls = [
        line.strip()
        for line in LEAN_DECLS_PATH.read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    tex_set, file_set = set(tex_decls), set(file_decls)
    if tex_set != file_set:
        missing_in_file = sorted(tex_set - file_set)
        extra_in_file = sorted(file_set - tex_set)
        print("ERROR: blueprint/lean_decls is out of sync with blueprint/src/chapters/*.tex!", file=sys.stderr)
        if missing_in_file:
            print(f"  Missing in lean_decls: {missing_in_file}", file=sys.stderr)
        if extra_in_file:
            print(f"  Extra in lean_decls: {extra_in_file}", file=sys.stderr)
        return 1

    all_decls = index_lean_files()
    resolved: dict[str, str] = {}
    unresolved: list[str] = []
    for d in file_decls:
        if d in all_decls:
            rel, line = all_decls[d]
            resolved[d] = f"{rel}#L{line}"
        else:
            # Try parent declaration (e.g. structure field or inductive constructor)
            parts = d.split(".")
            found = False
            for k in range(len(parts) - 1, 1, -1):
                prefix = ".".join(parts[:k])
                if prefix in all_decls:
                    rel, line = all_decls[prefix]
                    resolved[d] = f"{rel}#L{line}"
                    found = True
                    break
            if not found:
                unresolved.append(d)

    OUT_HTML_PATH.parent.mkdir(parents=True, exist_ok=True)
    index_json = json.dumps(resolved, sort_keys=True, separators=(",", ":"))
    html = f"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8" />
  <title>Hypergeometric Monodromy Groups — Lean Declaration Lookup</title>
  <style>
    body {{ font-family: system-ui, -apple-system, sans-serif; max-width: 720px; margin: 3rem auto; padding: 0 1rem; line-height: 1.5; }}
    code {{ background: #f4f4f6; padding: 0.15em 0.35em; border-radius: 4px; }}
  </style>
</head>
<body>
  <h1>Hypergeometric Monodromy Groups — Lean Declaration Lookup</h1>
  <p id="status">Locating declaration…</p>
  <script>
    const REPO = {json.dumps(GITHUB_REPO)};
    const BRANCH = {json.dumps(GITHUB_BRANCH)};
    const DECL_MAP = {index_json};

    function targetUrl(decl) {{
      if (DECL_MAP[decl]) {{
        return `${{REPO}}/blob/${{BRANCH}}/${{DECL_MAP[decl]}}`;
      }}
      const shortName = decl.split('.').pop() || decl;
      return `${{REPO}}/search?q=${{encodeURIComponent(shortName)}}&type=code`;
    }}

    const hash = window.location.hash || "";
    const match = hash.match(/^#doc\\/(.+)$/);
    const status = document.getElementById("status");
    if (match) {{
      const decl = decodeURIComponent(match[1]);
      const url = targetUrl(decl);
      status.innerHTML = `Redirecting to <code>${{decl}}</code> on GitHub: <a href="${{url}}">${{url}}</a>`;
      window.location.replace(url);
    }} else {{
      status.innerHTML = `Browse the formalization source on <a href="${{REPO}}">GitHub</a> or return to the <a href="../../">Blueprint</a>.`;
    }}
  </script>
</body>
</html>
"""
    OUT_HTML_PATH.write_text(html, encoding="utf-8")
    print(
        f"Blueprint doc index built: {len(resolved)}/{len(file_set)} unique declarations resolved "
        f"({len(unresolved)} GitHub-search fallbacks) -> {OUT_HTML_PATH.relative_to(REPO_ROOT)}"
    )
    if unresolved:
        print("  Fallback decls (sample):", unresolved[:10])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
