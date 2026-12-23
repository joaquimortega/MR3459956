# Quality pass (Tau Ceti filters)

Two passes (2026-12-23) by an agent that had not written the proofs, on all the modules: first `Abstract/`, `Fock/`, `Model/`, `Main.lean` and most of `Dbar/` and `Geometry/`, then `Geometry/Positive*` and `Geometry/Big*`.
`Defs.lean`, the statements of `Main.lean` and `FockHypersurfaces/` were not edited in them.

## Mechanical checks on the final tree
* `scripts/lbuild FeketeManifolds FMSolution`: success, no warning (Mathlib standard linter set).
* `#lint in FeketeManifolds` (14 linters): 1403 declarations plus 988 generated ones, no error.
* Axioms of all the 2470 theorems of `FeketeManifolds/` and `FockHypersurfaces/`: `propext`, `Classical.choice`, `Quot.sound` only.
* `python3 scripts/check_statements.py`: the statements were frozen after the reviews (tag `scaffold-reviewed`). Since then `corollary2` lost the hypothesis `1 ≤ n`, the interpolation part of Theorem 6 lost the hypothesis that the array is separated, and auxiliary statements lost unused arguments.
* `scripts/make_challenge.py` regenerates `FMChallenge.lean` with no change, and `scripts/check_constants.sh` finds its 91 constants equal to those of the project.
* `NatBinders.lean` (a script that lists the variables of type `ℕ` in the statements): only dimensions, levels and indices.
* No `sorry`, `axiom`, `native_decide`, `set_option` or `nolint` in `FeketeManifolds/`. 75 files, 32777 lines; no proof has more than 100 lines, no file more than 1500.
* `scripts/KernelProfile.lean` (before the last three modules were merged): no proof that is expensive for the kernel.

## Q1–Q6
* **Q1, library duplicates: changed.** Lemmas of Mathlib, Tau Ceti and AnalysisToolkit replace hand proofs: separated sequences, `TauCeti.existsUnique_restrict_eq`, `LinearMap.det_restrictScalars_eq_normSq`, Gaussian integrals, volumes of balls, analyticity of differentiable functions. Kept, because the module of Tau Ceti
  was not compiled in the store: the rotation invariance of the Lebesgue measure (`MeasureTheory.Measure.Haar.ComplexRotation`), the Gaussian mean value property (`Analysis.SpecialFunctions.Gaussian.HolomorphicReproducing`), the analyticity of symmetric functions of zeros (`Analysis.Analytic.Multiset`). The search was by name and keyword.
* **Q2, project duplicates: changed.** One copy of the lemmas on the density ratio, integrability of sections, Gaussian integrals, charts of a local model, cut-off sections and determinants. Left: `extSection` (`Big`) and `extendFrame` (`Positive`) are similar constructions.
* **Q3, hypotheses and imports: changed.** Unused arguments (from `#lint`), unused `have`s and imports removed. It was not checked systematically whether hypotheses can be weakened.
* **Q4, proofs: changed.** Long proofs were split. No argument was replaced by another one.
* **Q5, names and docstrings: changed.** Every declaration has a docstring, private ones included.
* **Q6, blueprint.** The documents are the original plans, with implementation notes; the notes on the final proofs are in the module docstrings.

## Candidates for the library
General lemmas that could go to a common library; (p) marks private ones. That they are missing from Mathlib, Tau Ceti and AnalysisToolkit was only checked by name and keyword.

| Name | File | Statement |
|---|---|---|
| `setIntegral_ball_eq_smul` | `Fock/Basic` | mean value property on balls of `ℂⁿ` for holomorphic functions |
| `norm_sq_le_setIntegral_ball` | `Geometry/Gluing/Basic` | `‖f z‖²` is at most its average over a ball, `f` entire on `ℂⁿ` |
| `norm_rpow_mul_volume_le` (p) | `Geometry/Regular` | sub-mean value property of `‖F‖^p`, `p ≥ 0`, on balls of `ℂⁿ` |
| `det_complexHessian_comp` | `Geometry/Curvature` | the determinant of the complex Hessian of `u ∘ F` has the factor `‖det F'‖²` |
| `exists_convex_ramp` (p) | `Dbar/Local` | smooth convex nondecreasing function, `0` before `t₁`, slope `1` after `t₂` |
| `exists_holomorphic_near` | `Dbar/Local` | an entire function near a smooth one, with the weighted `∂̄` energy, for weights with Levi form `≥ K` |
| `exists_norm_sq_le_fockSq` | `Fock/Basic` | pointwise bound in the Bargmann–Fock space of `ℂⁿ` |
| `fock_reproducing` | `Fock/Basic` | reproducing formula in `BF²(ℂⁿ)`; Tau Ceti assumes a stronger `L¹` condition |
| `exists_tendsto_of_locally_bounded` | `Fock/Basic` | normal families along ultrafilters, on exhausting balls |
| `exists_tendstoWeakly` | `Fock/Basic` | uniformly separated sets have weak limits along ultrafilters |
| `exists_sum_exp_le` | `Fock/Uniqueness` | Gaussian sums over separated sets are uniformly bounded |
| `exists_linearEquiv_form_eq_norm_sq` | `Geometry/Normal/Linear` | a positive hermitian form on `ℂⁿ` is `‖z‖²` in suitable linear coordinates |
| `abs_taylor_remainder_le` | `Geometry/Normal/Linear` | second order Taylor formula with cubic remainder |
| `exists_volume_annulus_le` | `Geometry/Volume/Balls` | uniform volume of annuli on a compact Riemannian manifold (from MR2956935) |
| `setLIntegral_measure_ball` (p) | `Abstract/Invariance` | Tonelli swap of `ν(ball z s)` over `A` and `V(A ∩ ball w s)` |
| `wasserstein_le_of_complex_coupling` | `Abstract/Wasserstein` | bound of the Wasserstein distance from a complex coupling |
| `abs_det_restrictScalars_le` | `Geometry/Positive/Basic` | a complex linear map of `ℂⁿ` of norm `≤ B` has real determinant `≤ B^(2n)` |
| `exists_le_levi` | `Geometry/Big/Correction` | a positive Levi form is bounded below on compact sets |
| `contMDiffAt_restrictScalars_of_mdifferentiableOn` | `Geometry/Positive/Basic` | a holomorphic function on a complex manifold is smooth for the real structure |
| `Weierstrass.exists_div`, `Weierstrass.exists_norm_remCoeff_le` | `Geometry/Big/Weierstrass` | Weierstrass division on a whole polydisc with parameters, with bounds of the remainder |
| `norm_le_of_jet_eq_zero` | `Geometry/Big/Jet` | Schwarz's lemma of order `T` in several variables |
| `finrank_polySpace_le` | `Geometry/Big/Jet` | dimension of the polynomials of degree `< T` in each variable |
| `exists_holomorphic_quadratic`, `exists_quadratic_model` | `Geometry/Big/Model` | a weight with positive Levi form is comparable to `‖w‖²` after subtracting twice the real part of a holomorphic polynomial |
| `integral_radial_mul_holomorphic` | `Geometry/Positive/Weight` | mean value property on `ℂⁿ` for radial weights with compact support |
| `abs_hess_sqrt_le` | `Geometry/Positive/Weight` | the first two derivatives of `√(1 + k‖U‖²)` |
| `exists_norm_le_of_norm_mul_le` | `Geometry/Big/Disc` | a bound of `fσ` gives a bound of `f` on compact sets, `σ` holomorphic and not zero |
| `exists_ne_zero_of_mem_sections` | `Geometry/Big/Basic` | identity theorem for holomorphic sections |
| `preconnectedSpace_of_isRiemannianManifold` | `Geometry/Big/Basic` | a Riemannian manifold with finite distance is connected |
