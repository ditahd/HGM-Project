import HGM.Dwork.LagrangianModel
import HGM.Dwork.OrthogonalLift
import HGM.Dwork.Domination
import HGM.Dwork.Main
import HGM.Dwork.ModelSupplements
import HGM.Dwork.SignedLiftPowers
import HGM.Dwork.PolynomialLiftIdentification
import HGM.Dwork.RealizationFlags

/-!
# Part III: The Dwork Family (`HGM.Dwork`)

Public entrypoint for the unconditional Lean 4 formalization of Part III
(*The Dwork Family*, §§12–15, Theorems F–G, Proposition H, Corollaries 15.1–15.2):
- `HGM.Dwork.LagrangianModel`, `HGM.Dwork.RealizationFlags` — §§13.1–13.2: Lagrangian mirrors,
  `Sp_2(R, σ)` realization, flag chamber, Proposition 13.1 (`prop:realization`), Lemma 13.2
  (`lem:flag`), Proposition 13.3 (`prop:flag-chamber`).
- `HGM.Dwork.OrthogonalLift`, `HGM.Dwork.SignedLiftPowers`,
  `HGM.Dwork.PolynomialLiftIdentification` — §§13.3–13.4: `Sym_2(A)` orthogonal lift,
  Proposition 13.4 (`prop:lift-sym`), unified finite-order cone criterion, Proposition 13.5
  (`prop:criterion`).
- `HGM.Dwork.Domination` — §14: Clebsch–Gordan kernel closure, symmetric order intervals,
  reciprocal `q`-product positivity, Lemmas 14.1–14.3 (`lem:kernels-unified`,
  `lem:domination-reduction`, `lem:positive-cutoffs`), Proposition H (`prop:domination`).
- `HGM.Dwork.Main` — §15: Corollary 15.1 (`cor:certificates`), split signature `(r + 1, r)`,
  Galois-orbit non-integrality, direct topological discreteness, Theorem G (`thm:family`),
  Theorem F (`thm:dwork-main`), Corollary 15.2 (`cor:higher-lifts`).
-/
