# Blueprint: Equidistribution estimates for Fekete points on complex manifolds (MR3459956)
N. Lev, J. Ortega-Cerdà, J. Eur. Math. Soc. 18 (2016), 425–464. `literature/2016JEMS.pdf` is authoritative. Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, Tau Ceti `b1f62893`, AnalysisToolkit `v0.3.0`. Namespace `FM`.
## Scope
All numbered results of the paper (Theorems 1–6, 8, 9; Corollaries 1–3; Lemmas 1–16; Propositions 1–5), the invariance of the density under change of metric (9.1), and the quoted results that are used: (8), (9), (10), (34) (with the error `O(k^{n-1/2})`, enough for all the theorems), the universality of the Bergman kernel, (37) and the small balls, (42), (43), no simultaneous sampling and interpolation in `BF²(ℂⁿ)`, the one-variable facts of [SW92, Sei92] that are needed, the bigness of `L`.
Not formalized: Theorem 7 (Demailly–Nadel), avoided; the complete expansion of the Bergman kernel; Remark 2 (`Lᵖ` arrays, no statement).
## Design
* `Defs.lean`: definitions of the paper, Mathlib only (goes to the challenge file). `Main.lean`: main theorems.
* Layer A `Abstract/`: a section, in unit frames, is a function `X → ℂ`; `SectionSystem`, with the hypotheses `VolumeBounds`, `IsRegular`, `IsPositive`. Sections 2.2–7 of the paper.
* Layer B `Dbar/`, `Geometry/`: line bundles satisfy the hypotheses. Hörmander on `ℂⁿ` + gluing replaces Hörmander on manifolds.
* Layer C `Fock/`: Bargmann–Fock space. Layer D `Model/`: `LocalModel` (scaled normal coordinates), Theorem 6, Theorem 5, Section 9.
## Changes with respect to the paper, with reasons
* The critical density is `1/((2π)ⁿn!)`: correction (NOTEBOOK).
* Lemma 6 with integers `d` for `εk`. Lemma 13, (39), with `r ≥ 1`: correction.
* Lemma 16 without singular metrics (multiplication by a section of `Lᴺ⊗A⁻¹` instead): the theorem of Demailly–Nadel is not available.
* Section 9: uniqueness lemmas in the Fock space instead of the density theorems of Seip–Wallstén for the strict necessity (valid for all `n`); the sufficiency follows the paper, with Jensen and `FH.exists_extension` in the place of [SW92].
## Modules and documents
| Files | Document |
|---|---|
| Abstract/{Defs, Kernel, Fekete, Landau, Decay, Density, Equidistribution, Wasserstein} | A_abstract.md |
| Dbar/Local, Geometry/{Volume, Atlas, Sections, Regular, Gluing, Curvature, Normal, Positive, Big, Isotropic} | B_geometry.md |
| Fock/{Defs, Basic, Uniqueness, OneVariable}, Model/{Defs, Limits, Simultaneous, Bergman, Strict, OneDim}, Abstract/{Levels, Invariance} | C_fock_model.md |
| Main | assembly: `system`, `isFekete_iff`, … and `ν = V.withDensity (β/crit)` |
The statement in the Lean file is the binding one.
