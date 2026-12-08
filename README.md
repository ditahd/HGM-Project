# Hypergeometric Monodromy Groups

Lean 4 + Mathlib (`v4.28.0`) formalization and Blueprint for *Hypergeometric Monodromy Groups* by J. Maxwell Riestenberg, Diaaeldin Taha, and Anna Wienhard.

- **Website:** https://ditahd.github.io/HGM-Project/
- **Blueprint:** https://ditahd.github.io/HGM-Project/blueprint/
- **Dependency graph:** https://ditahd.github.io/HGM-Project/blueprint/dep_graph_document.html

## Build & Verify

Install Lean 4 via [`elan`](https://github.com/leanprover/elan) (matching `lean-toolchain`), fetch prebuilt Mathlib oleans, and run the full build and verification:

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

For a Lorentzian-only build and check:

```sh
lake build HGM.Lorentzian
lake env lean VerifyLorentzian.lean
```

## Blueprint

Requires [`leanblueprint`](https://github.com/PatrickMassot/leanblueprint) and Graphviz:

```sh
leanblueprint web
python3 blueprint/scripts/build_doc_index.py
leanblueprint pdf
python3 blueprint/scripts/build_site.py
```

## Layout

- `HGM/Core/` — shared mathematical foundations and models
- `HGM/Monoid/` — Part I: New Thin Families
- `HGM/Lorentzian/` — Part II: Lorentzian Hypergeometric Monodromy Groups
- `HGM/Dwork/` — Part III: The Dwork Family
- `HGM/Extras/` — standalone companion results and examples
- `Verify.lean`, `VerifyLorentzian.lean` — end-to-end axiom and Blueprint checks
- `blueprint/` — Blueprint sources (`blueprint/src/`)
- `docs/` — per-part theorem inventories and statement-fidelity notes
