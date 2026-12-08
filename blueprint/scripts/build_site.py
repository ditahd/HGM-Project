#!/usr/bin/env python3
"""Assemble the complete static site in _site/ for local preview and GitHub Pages.

Layout:
  _site/
  ├── index.html          (minimal landing page from home_page/index.html)
  ├── blueprint.pdf       (printable PDF from blueprint/print/print.pdf, if present)
  ├── docs/find/index.html (Lean declaration lookup redirector)
  └── blueprint/          (HTML blueprint + dependency graph from blueprint/web/)
"""

from __future__ import annotations

import shutil
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
HOME_PAGE = REPO_ROOT / "home_page"
BLUEPRINT_WEB = REPO_ROOT / "blueprint" / "web"
BLUEPRINT_PDF = REPO_ROOT / "blueprint" / "print" / "print.pdf"
SITE_DIR = REPO_ROOT / "_site"


def main() -> int:
    if not BLUEPRINT_WEB.is_dir():
        raise SystemExit(f"Missing {BLUEPRINT_WEB}; run `leanblueprint web` first.")
    if not (HOME_PAGE / "index.html").is_file():
        raise SystemExit(f"Missing {HOME_PAGE / 'index.html'}.")

    if SITE_DIR.exists():
        shutil.rmtree(SITE_DIR)
    SITE_DIR.mkdir(parents=True)

    # Landing page at site root
    for item in HOME_PAGE.iterdir():
        dest = SITE_DIR / item.name
        if item.is_dir():
            shutil.copytree(item, dest)
        else:
            shutil.copy2(item, dest)

    # Blueprint web under /blueprint/
    bp_dest = SITE_DIR / "blueprint"
    shutil.copytree(BLUEPRINT_WEB, bp_dest)

    # Add a quiet return link to the project landing page in each Blueprint sidebar
    marker = '<li ><a href="dep_graph_document.html">Dependency graph</a></li>'
    replacement = (
        '<li ><a href="dep_graph_document.html">Dependency graph</a></li>\n'
        '<li style="margin-top:0.6rem;padding-top:0.5rem;border-top:1px solid #e4e4e7">'
        '<a href="../">&larr; Project home</a></li>'
    )
    for html in bp_dest.glob("*.html"):
        txt = html.read_text(encoding="utf-8")
        if marker in txt and "&larr; Project home" not in txt:
            html.write_text(txt.replace(marker, replacement, 1), encoding="utf-8")

    # Expose Lean declaration lookup at /docs/find/index.html (matching \dochome)
    docs_src = BLUEPRINT_WEB / "docs"
    if docs_src.is_dir():
        shutil.copytree(docs_src, SITE_DIR / "docs")

    # Expose compiled Blueprint PDF at /blueprint.pdf
    if BLUEPRINT_PDF.is_file():
        shutil.copy2(BLUEPRINT_PDF, SITE_DIR / "blueprint.pdf")
        print(f"Copied {BLUEPRINT_PDF.relative_to(REPO_ROOT)} -> _site/blueprint.pdf")
    else:
        print("Warning: blueprint/print/print.pdf not found; _site/blueprint.pdf omitted.")

    # Disable Jekyll processing on GitHub Pages
    (SITE_DIR / ".nojekyll").write_text("", encoding="utf-8")

    print(f"Static site assembled at {SITE_DIR.relative_to(REPO_ROOT)}/")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
