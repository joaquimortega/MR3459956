# Formalization of Lev and Ortega-Cerdà, *Equidistribution estimates for Fekete points on complex manifolds* (2016)

A Lean 4 / Mathlib formalization of

> N. Lev, J. Ortega-Cerdà, *Equidistribution estimates for Fekete points on complex manifolds*, J. Eur. Math. Soc. **18** (2016), 425–464. [doi:10.4171/JEMS/594](https://doi.org/10.4171/JEMS/594). MR3459956.

Page numbers are those of the journal. The formalization was directed by one of the authors.

Let `X` be a compact complex manifold of dimension `n` and `(L, φ)` a holomorphic line bundle with a smooth positive hermitian metric. The Fekete points of level `k` are the points of `X` that maximize `|det(sᵢ(xⱼ))|` for a basis of the holomorphic
sections of `Lᵏ`. The paper proves that they are equidistributed with respect to `(i∂∂̄φ)ⁿ`, with a sharp rate in the Wasserstein distance, by comparing them with sampling and interpolation arrays, for which it proves density conditions of Beurling–Landau type.

## What is proved

All the numbered results of the paper except Theorem 7 (Demailly–Nadel), which the paper quotes, with complete proofs: no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`, and **no hypothesis taken from the literature**.

| Paper | Lean | File |
|---|---|---|
| Theorem 1: equidistribution on balls | `FM.Main.theorem1` | `Main.lean` |
| Theorem 2: Wasserstein distance `≃ 1/√k`; lower bound for all sets of the same cardinality | `FM.Main.theorem2`, `FM.Main.theorem2_lower` | `Main.lean` |
| Theorem 3: density conditions, with the rate | `FM.Main.theorem3_sampling`, `FM.Main.theorem3_interpolation` | `Main.lean` |
| Corollary 1, with strict inequalities in all dimensions | `FM.Main.corollary1_sampling`, `FM.Main.corollary1_interpolation` | `Main.lean` |
| Theorem 4: characterization in dimension one | `FM.Main.theorem4_sampling`, `FM.Main.theorem4_interpolation` | `Main.lean` |
| Theorem 5: no array is both sampling and interpolation | `FM.Main.theorem5` | `Main.lean` |
| Corollaries 2, 3 | `FM.Main.corollary2`, `FM.Main.corollary3` | `Main.lean` |
| Theorems 8, 9 | `FM.Main.theorem8`, `FM.Main.theorem9` | `Main.lean` |
| Theorem 6: weak limits | `FM.LocalModel.isFockSampling_of_tendstoWeakly`, `FM.LocalModel.isFockInterpolation_of_tendstoWeakly` | `Model/Limits.lean` |
| Lemmas 1–3, 6 | | `Abstract/Kernel.lean`, `Abstract/Fekete.lean` |
| Lemmas 7–11 | | `Abstract/Landau.lean` |
| Lemmas 5, 12–15 | | `Abstract/Decay.lean`, `Abstract/Density.lean`, `Abstract/Equidistribution.lean` |
| Lemma 4 and (10); Lemma 16 | | `Geometry/Regular.lean`; `Geometry/Positive.lean`, `Geometry/Big.lean` |
| Propositions 1–4; Proposition 5, in all dimensions | the last one is `FM.LocalModel.exists_interpolation_shift` | `Abstract/Levels.lean`; `Model/Strict.lean` |
| Section 9.1: the condition (48) on the lower density does not depend on the metric of `X` | `FM.density_condition_invariant` | `Abstract/Invariance.lean` |

The results that the paper quotes and uses are proved too: the estimates (8), (9), (10) of the Bergman kernel, (34) with the error `O(k^{n-1/2})`, which is what the theorems need, the universality of the scaled kernel, the volume of small balls and shells (37),
the bounds (42), (43) of the Wasserstein distance, the facts on the Bargmann–Fock space, and the bigness of a semipositive line bundle that is positive at a point (Siu), with an elementary proof. The global holomorphic sections come from
Hörmander's theorem on `ℂⁿ` and a gluing procedure; with the bigness, this replaces the theorem of Demailly and Nadel (Theorem 7).

Not formalized: Theorem 7 (Demailly–Nadel), which is not needed; the complete asymptotic expansion of the Bergman kernel; Remark 2 (`Lᵖ` arrays), which has no precise statement in the paper.

## Statements

- The final statements are in [`FeketeManifolds/Main.lean`](FeketeManifolds/Main.lean), and use only Mathlib and the definitions of [`FeketeManifolds/Defs.lean`](FeketeManifolds/Defs.lean).
- `X` is a compact manifold with charts in `ℂⁿ` with a smooth Riemannian metric, its distance (so `X` is connected) and its volume, `IsVolume`. The paper takes a hermitian metric; only the theorems in dimension one use it (`IsHermitianMetric`).
- A line bundle is a cover with transition functions and local weights, as in Section 2.1. A section is a family of local functions.
- `ν` is the measure `(i∂∂̄φ)ⁿ` (`IsCurvatureMeasure`), with `(i∂∂̄|z|²)ⁿ = 2ⁿn! dm`. **The critical density is `1/((2π)ⁿn!)`; the paper prints `1/(πⁿn!)`**, which does not agree with the usual convention (NOTEBOOK, erratum 1).
- Theorem 1 has the condition `r ≥ 1/√k`, which is implicit in the paper: for a fixed `r` it holds for all large `k` (erratum 3).
- In Theorem 5 that `X` is projective is expressed by the existence of a positive line bundle.
- The densities take values in `[0, ∞]`.
- The lemmas and propositions are stated for spaces of sections with the estimates of the Bergman kernel (`SectionSystem`), and some of them in the form that is used: Lemma 4 is the estimate `| |s(x)| - |s(y)| | ≤ C√k sup|s| d(x, y)`, and Lemma 16 has an explicit cut-off function
  and constants that do not depend on the point (positive bundles) or a suitable point (semipositive bundles).

## Repository

| Path | Content |
|---|---|
| `FeketeManifolds/` | the formalization. `Abstract/`: the arguments of the paper for spaces of sections with the kernel estimates. `Dbar/`, `Geometry/`: line bundles satisfy them. `Fock/`: the Bargmann–Fock space. `Model/`: scaled coordinates, weak limits, dimension one |
| `FockHypersurfaces/` | Hörmander's theorem on `ℂⁿ` and interpolation in one variable, copied from another formalization of the same author: [`VENDORED.md`](VENDORED.md) |
| `FMChallenge.lean`, `FMSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design and proof documents |
| `reviews/` | independent reviews of the definitions, statements and proof documents |
| `NOTEBOOK.md` | errors, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

## Checks

- [comparator](https://github.com/leanprover/comparator) accepts the 14 main theorems ("Your solution is okay!", one run with 12 GB). `FMChallenge.lean` states them with Mathlib only. See [`comparator/README.md`](comparator/README.md) and the log `comparator/last_run.log`.
- `lake build` gives no warning in `FeketeManifolds/` (Mathlib standard linter set) and `#lint` finds nothing. See [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).
- The axioms of all the 2470 theorems of the project are `propext`, `Classical.choice` and `Quot.sound`.
- `FeketeManifolds/` has 75 files and about 32800 lines; `FockHypersurfaces/` has about 7800 lines.

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, AnalysisToolkit `v0.3.0` (a private library of the same author; Mathlib and Tau Ceti come through it).

```sh
lake exe cache get
lake build FeketeManifolds
```
