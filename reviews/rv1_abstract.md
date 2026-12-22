# Review rv1: `Defs.lean` and the abstract layer

Reviewed: `FeketeManifolds/Defs.lean`, `Abstract/*`, `blueprint/A_abstract.md`, D1 and D4 of `C_fock_model.md`, NOTEBOOK entries for Sections 2–7, against `literature/2016JEMS.pdf`.
Lean checks: `scratch/rv1_check.lean`, `scratch/rv1_check2.lean` (the second compiles without errors; in the first the last example fails for a `simp` reason and is redone in the second).

## Verdicts
| File | Verdict |
|---|---|
| `Defs.lean` | OK, faithful, no change |
| `Abstract/Defs.lean` | OK (one redundant field, 10) |
| `Abstract/Kernel.lean` | true; one unused hypothesis (2) |
| `Abstract/Fekete.lean` | true; unused hypotheses (2, 4, 6) |
| `Abstract/Landau.lean` | true; unused hypotheses (2, 5) |
| `Abstract/Decay.lean` | OK |
| `Abstract/Density.lean` | true; (38) can be stated as printed (7) |
| `Abstract/Equidistribution.lean` | true (6) |
| `Abstract/Wasserstein.lean` | OK |
| `Abstract/Levels.lean` | true; (2)–(6); one proof gap (8) |
| `Abstract/Invariance.lean` | true; unused hypotheses (9) |
| `A_abstract.md` | complete enough; small gaps (11) |
| `C_fock_model.md` D1, D4 | gaps (8), (9), (12) |
| `NOTEBOOK.md`, Sections 2–7 | one entry wrong: (34) is correct as printed (1) |

**No blocker: I found no false statement.** One major (NOTEBOOK). The rest is minor, but finding 2 should be fixed before the freeze, because `GUIDE_impl.md` tells the implementers to stop on an unused hypothesis.

## Major
**1. NOTEBOOK, erratum 1: (34) is listed among the wrong formulas, but it is correct; (49) is missing.**
With `V` the Riemannian volume, `φ=|z|²`, `λ_j=1`, the Bergman function of `e^{-k|z|²}` is `(k/π)ⁿ`: this is (34) as printed. Only (33) lacks the factor `2ⁿ`, and then `π⁻ⁿλ₁⋯λₙ kⁿ dV = kⁿ(i∂∂̄φ)ⁿ/((2π)ⁿn!)`.
The Lean code uses (34) as printed (`IsPositive`, `β = π⁻ⁿλ₁⋯λₙ`). If instead `V` is normalized so that (33) holds (`V=ωⁿ/n!`, `ω=i∑ξ_j∧ξ̄_j`), then (34) is the wrong one. In no normalization are both wrong, and `1/((2π)ⁿn!)` results in both cases.
Fix: "(Theorem 3, Corollary 1, Theorem 4, (33), Lemma 13, (40), (41), Section 7.2, Corollary 3, (47), (48), (49), (52))", and add: "(34) is correct as printed for the Riemannian volume `V`".
The correction of the constant itself is right: `ℂP¹`, `O(1)`: mass `2π`, `dim = k+1`; in general `∫(i∂∂̄φ)ⁿ=(2π)ⁿc₁(L)ⁿ` and `dim H⁰(Lᵏ)~kⁿc₁(L)ⁿ/n!`. `IsCurvatureMeasure` (`2ⁿn! det`), `criticalDensity`, `hν` and `eq_withDensity` agree with it.

## Minor, to fix before the freeze
**2. Unused hypotheses.** The statements are true without them and the written proofs do not use them.
* `kernel_self`: drop `hH` (the definition gives `∑|b_j(x)|²` or `0`; checked in Lean):
  `theorem kernel_self (x : X) : kernel V H x x = (‖kernel V H x x‖ : ℂ)`
* `IsFeketeSet.card_eq`, `IsFeketeSet.exists_lagrange`: drop `(hH : IsSectionSpace H)`. `IsFeketeSet` contains a basis indexed by `Fin _`, so `H` is finite dimensional, and continuity is not used.
  `theorem IsFeketeSet.card_eq {F : Finset X} (hF : IsFeketeSet H F) : F.card = finrank ℂ H`, and the same for `exists_lagrange`.
* `exists_eigenbasis`, `sum_concentrationEigenvalue`, `sum_concentrationEigenvalue_sq`: drop `(hΩ : MeasurableSet Ω)` (`setIntegral_le_integral` has no measurability hypothesis). It is needed in Lemma 9, for `Ωᶜ`.
* `le_eigenvalueCount`: drop `(h0 : 0 < γ)`. `eigenvalueCount_le`: drop `(h1 : γ < 1)`. Both elementary inequalities are checked in Lean without them.
* `isInterpolationFor_of_almost_lagrange`: drop `(hH : IsSectionSpace H)`.

**3. `isSamplingFor_of_sup`: the hypothesis should ask only for `0 ≤ m`.** With `m` negative allowed and `Λ = ∅`, it is false (`X ≠ ∅`), so the case `Λ = ∅` is vacuous, and whoever proves the hypothesis must first exclude `Λ_k = ∅`. The proof uses only `m = max_Λ |s| ≥ 0`. Fix:
`(∀ s ∈ S.H (k + d), ∀ m : ℝ, 0 ≤ m → (∀ a ∈ Λ, ‖s a‖ ≤ m) → ∀ x, ‖s x‖ ≤ M * m) →`
It remains true for `Λ = ∅` (`m = 0` gives `H (k+d) = 0`, hence `P_x = 0` and `s = 0`). Make the same change in the conclusion of `LocalModel.exists_sup_sampling` (`Model/Strict.lean`), whose proof by contradiction normalizes `s_j` and tacitly has `m ≥ 0`.

**4. `1 ≤ M` is not needed** in `isInterpolationFor_of_lagrange`, `isSamplingFor_of_sup`, `isInterpolationFor_of_L1`. If `Λ ≠ ∅`, `1 = ‖l a a‖ ≤ M` (respectively `≤ C M`, and `0 ≤ M` from `s = 0`, `m = 1`); if `Λ = ∅`, take `s = 0`. Fix: delete `1 ≤ M →`.

**5. `0 < B`, `0 < C` are not needed** in `eigenvalueCount_le_card`, `card_le_eigenvalueCount`, `landau_sampling`, `landau_interpolation`, `density_sampling`, `density_interpolation` (the bounds contain `max 1 B`, `max 1 C`, and sampling with `B` gives the upper inequality with `max 1 B`), nor in `exists_isSeparatedAt_of_interpolation`, `lt_lowerDensity_of_sampling_shift`, `upperDensity_lt_of_interpolation_shift`. Fix: delete them. Optional, since all the applications have them.

**6. `[Nonempty X]` is not needed** in `exists_isFeketeSet` (for `X = ∅`, `F = ∅` works, checked in Lean), `fekete_equidistribution` (a point `x` is given), `lt_lowerDensity_of_sampling_shift` and `upperDensity_lt_of_interpolation_shift` (for `X = ∅` the densities are `⊤` and `0`). It is needed in `density_fekete`. Fix: delete it in these four.
Also `1 ≤ n` follows from `VolumeBounds V (2 * n)` when `X ≠ ∅` (`le_ball` with `r = 0`; checked in Lean). Harmless; I would keep it.

**7. `density_sampling`: (38) is true as printed, for all `r > 0`.** For `r < 1` the left side is `≤ crit - K ≤ 0` if `K ≥ crit`. Only (39) needs `r ≥ 1`. Fix: `0 < r →` in the place of `1 ≤ r →` in `density_sampling`, one line in A5 ("take `K ≥ crit`"), and correct the header of `Density.lean` and the README ("Lemma 13 with `r ≥ 1`"): only (39) is corrected.

**8. D1, "Shifts", interpolation: gap.** `Λ_k` is `δ`-separated at level `k`, but Lemma 13 is applied at the lower level `k' = k-⌊εk⌋`, where `δ/√k < δ/√k'`: `IsSeparatedAt δ k' (Λ k)` is false in general. Add: "at level `k'` the set is `δ√(1-ε)`-separated, since `k' ≥ (1-ε)k`; use Lemma 13 with this constant, and `R ≥ 1/√(1-ε)` so that `ρ√k' ≥ 1`". For sampling `k' ≥ k` and `δ` is good. The same remark is needed in D2 where Prop. 4 is applied to `Λ_k` at a level below `k`. The statements are true.
(`hΛ` in `upperDensity_lt_of_interpolation_shift` could even be dropped, by `exists_isSeparatedAt_of_interpolation`.)

**9. `density_condition_invariant`.** True.
* `hνV` is not used by the proof of D4 (`ν` of the balls and shells of `Y` comes from `hshell`, also with `r = 0`; the lower bound uses `hVν`). Drop it. `hm : 2 ≤ m` follows from the other hypotheses; drop it, or drop `m` and write `2 * n`.
* `hΛ` and `h2` serve only to bound `μ_k(B₂)`. This is avoidable: `f̃_r ≤ (1+K₁)f_r` and `f̃_r ≥ (1-K₁)f_r` give directly `μ_k(B₂(y,(R+cr)/√k)) ≥ ((1-K₁)/(1+K₁))(q+ε)ν(B₂(y,(R-cr)/√k))`. Either keep the paper's estimate and the two hypotheses, or drop both.
* The last sentence of D4 ("If `R/√k>diam` the statement is still used only for `k` large") is not an argument. Replace by: "`diam X > 0`, because `hball` excludes a point; choose `k₁ ≥ max(k₀,1)` with `(R+cr)/√k₁ ≤ c·diam X`, so that `le_ball` applies to `B₂(y,ρ) ⊇ e(B₁(e⁻¹y,ρ/c))`, and with `r/√k₁ < r₀`". The final radius of the theorem is `R+cr`.
* The docstring speaks of a function `v` that no longer exists: it is `ω r^m`.

**10. `IsPositive.diag` is redundant.** The upper bound is `decay` at `x = y`; the lower one follows from `asymptotics`, continuity and positivity of `β`, and compactness. Fix (optional): remove the field and prove it as a lemma `IsPositive.diag` in `Kernel.lean` (with `[CompactSpace X]`). As it is, it is only one more obligation for layer D.

**11. `A_abstract.md`, details for a literal implementer.**
* Lemma 11: `γ = 1/(2K₀max(1,C)) < 1` requires `K₀ ≥ 1`; write `K₀ := max(1, …)`.
* (40): `submean` is applied to `y ↦ K(y,x)` at `y = a` (not to `x ↦ K(x,y)`), with (5).
* `exists_eigenbasis`: `ip` is linear in the first variable, so for `M_{pq}=ip(V|Ω)(b_p,b_q)=(UDU*)_{pq}` the new basis is `b'_i=∑_p conj(U_{pi}) b_p`.
* `omit … in`: the completed proofs will trigger `linter.unusedSectionVars` (verified for `conj_kernel`). At least: `continuous_norm` (`CompactSpace`, `MeasurableSpace`, `BorelSpace`); `conj_kernel`, `kernel_mem`, `kernel_self` (all the instances but `MeasurableSpace`); `sum_le`, `encard_shell_le`, `wasserstein_withDensity_le`, `le_wasserstein`, `exists_isSeparatedAt_of_interpolation` (`V.IsOpenPosMeasure`); `exists_isSeparatedAt` (`CompactSpace`, `BorelSpace`, both on `V`); `wasserstein_le_of_complex_coupling` (both on `V`); `isInterpolationFor_of_almost_lagrange` (`CompactSpace`, `BorelSpace`, both on `V`). `check_statements.py` ignores `omit … in`, so the implementers can add it; say so in `GUIDE_impl.md`.

**12. D1, Prop. 3.** "The unit ball of `Y*` is the closed convex hull of the `ζ·ev_x`" needs its proof: if `φ` is outside the closed convex hull `Q`, `geometric_hahn_banach_closed_point` in the finite-dimensional `Y*` and reflexivity give `s ∈ Y` with `Re φ(s) > sup_{x,ζ} Re ζ s(x) = sup|s|`, so `‖φ‖ > 1`. For the factor 2: `Q` has nonempty interior (the `ev_x` span `Y*`), and the interior of a convex set is that of its closure, so `φ/2` is in the convex hull itself. Riesz representation is not directly available, because the sections in unit frames are not continuous. If `H k = 0` or `Λ = ∅`, treat apart.

**13. NOTEBOOK, small additions (Sections 2–7).**
* Entry 2: "only (39); (38) is true for all `r > 0`". Entry 3: the same restriction `R ≥ 1` applies to (40).
* p. 447, proof of Theorem 1: with `δ` the separation constant the balls `B(λ,δ/√k)` are not disjoint; take `δ/2` (as in Lemmas 10, 11).
* Entries 2, 3, 4 and, in 8, those on Lemma 1, Lemmas 10 and 11, (39) and `B(z,R-δ/√k)` were checked against the PDF: correct.

## What was checked, without findings
* `Defs.lean`: `levi`, `complexHessian` (`∂_j∂̄_k = ¼(xx+yy+i(xy-yx))`), `φ_i-φ_j=log|g_ij|²`, `val`, `pow`, `tensor`, `dual`. `volume` on `Cn n` is `measureSpaceOfInnerProductSpace` (by `rfl`), as `IsVolume` and `2ⁿn!det` need. `IsFekete`: at a maximum the determinant is not zero, so `F` has `N` points; `N=0` gives `F=∅`; infinite dimension is excluded by the basis. Level `k=0` (`A/0=0`) is harmless: the definitions of arrays quantify over `k ≥ k₀`. `densityRatio`: `ν(ball)` is finite and positive for `r>0`; `0/0` occurs only for `r ≤ 0`, that is `R ≤ 0`, irrelevant for `R→∞`. `diam X=0`: empty families, consistent. `wasserstein`: the marginals force `ρ` to be a probability.
* `VolumeBounds`: consistent at `r=0`; `m=0` impossible for `X≠∅`; true for compact Riemannian manifolds.
* Lemma 6: levels `m+m'=d`, `k-d+m+m'=k`; `δ√(m/k)` at level `m`; (19) `d^{-n}`, (20) `(k/d)ⁿ`, total `k^{-n}(k/d)^{2n}`; sampling with `δ/√(1+D)` and `(1+D)ⁿ`; `D ≤ 0` vacuous since `d₀ ≥ 1`.
* Lemmas 7–11: signs, `1/(1-γ)`, `1/γ`; `γ` chosen before `z`, `r`; `r ≤ δ`; `N ≥ dim H`.
* Lemmas 12, 14, shells: `r^{2n-1}` also for `r<1` (from `r^{2n}`) and for `r/√k > diam X`; `encard_shell_le` for `r-2δ<0` and for `(δ/2)/√k > diam X`.
* Lemma 13, Theorem 3, Corollary 1: `r^{2n}/√k ≤ diam X·r^{2n-1}`; conversions to `ℝ≥0∞`.
* (40), (41), Theorem 1 (`r>diam`, `r=diam`), Lemma 5, `density_fekete` (`diam X>0` follows), Corollary 2 (`⌊(1±ε)k⌋`).
* Theorem 2: Lemma 15 with these conjugations; both marginals; lower bound with `D kⁿ` points; `TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace` exists with the needed form and is compiled.
* Propositions 1, 2, 4: exponents, `4C`, `(k-d)`.
* Interfaces with `Main.lean` and `Model/Strict.lean`: hypotheses and casts agree.
