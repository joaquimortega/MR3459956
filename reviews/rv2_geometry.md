# Review rv2: `Dbar/Local`, `Geometry/*`, `B_geometry.md`

Independent referee. The PDF, `Defs.lean`, `Abstract/Defs.lean`, `Model/Defs.lean`, all files of the layer, `FH.hormander` and the Tau Ceti/Mathlib sources were read.
Checked in Lean (`scratch/rv2_test.lean`, `scratch/rv2_omit.lean`): the elaborated signatures, `levi_eq` (`rfl`), all the `omit` lists of finding 5, the corrected `HasApprox`, and that the complex manifold structure gives the real one. Everything else is checked by hand.

## Verdicts
| File | Statements | Written proof |
|---|---|---|
| Dbar/Local | correct | correct and complete |
| Geometry/Volume | correct (section variables: 5) | **missing** (3) |
| Geometry/Atlas | correct; `hn` unused (4) | correct; two library names wrong (9) |
| Geometry/Sections | correct | correct (9: Montel path) |
| Geometry/Regular | correct; `hn` unused (4) | correct; a local lemma should be public (7) |
| Geometry/Gluing | correct, constants depend only on the atlas | correct; bookkeeping of `ε` (8) |
| Geometry/Curvature | correct; one hypothesis unused (4) | correct |
| Geometry/Normal | correct; `hn` unused (4) | correct |
| Geometry/Positive | `exists_localModel` **false** because of `HasApprox` (1); `kernel_decay` correct | correct with the change in (1) |
| Geometry/Big | `exists_localModel` **false** because of `HasApprox` (1); bigness correct; `hN`, `hn`, `Nonempty` superfluous (4) | the strategy is right; two gaps (2, 6) |
| Geometry/Isotropic | correct | correct, short (10) |

## Blocker
**1. `LocalModel.HasApprox` (`Model/Defs.lean`), hence `IsPositive.exists_localModel` and `IsSemipositive.exists_localModel`.** The right-hand side is a Bochner integral over `ball 0 (2 * M)` of a function that is only holomorphic on this open ball. If `|f|²` is not integrable the integral is `0`, and the statement asks for an exact equality.
Counterexample, for all `n ≥ 1` and `P ≠ ∅`. `f(w) = (w₁ - 2M)^{-(n+1)}` is holomorphic on `ball 0 (2M)`. For small `s` the ball of centre `(1-s)·2M e₁` and radius `Ms` is in the domain and there `|f|² ≥ (3Ms)^{-2n-2}`, volume `c s^{2n}`; so `∫|f|² ≥ c s^{-2}` for all `s`, and `f` is not square integrable. The error is then `0`. So `χ f = loc x k s` a.e., hence everywhere, on `ball 0 M` (both sides are continuous there). `loc x k s` is holomorphic on `ball 0 (r₀√k) ⊃ ball 0 (2M)` and equals `f` for `|w| < M/2`, so on `ball 0 M`; thus `(1-χ) f = 0` there, and `χ = 1` on `ball 0 M` because `f` has no zeros. This contradicts the continuity of `χ` and `χ = 0` on `|w| = M`.
Fix (the last line of `HasApprox`; it elaborates):
```lean
          (C / M ^ 2 * ∫ w in ball (0 : Cn n) M, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2))
```
This is what B8 proves (`energy g ≤ C (k/M²) k^{-n} ∫_{|w|<M}`), and `f` is continuous on `closedBall 0 M`, so the integral is a true one. For the entire functions of `BF²` used in C4 and D3 it is stronger than the bound with `2M`. (Other fix: add the hypothesis `IntegrableOn (fun w ↦ ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) (ball 0 (2 * M))`; not needed.)

## Major
**2. B9 (ii)–(iii): the Weierstrass step has no proof and the references do not help.** `FockHypersurfaces/Division.lean` states that it does *not* use Weierstrass division (it divides by a function with nonzero differential, `IsDefining`), and Tau Ceti has only the formal and `p`-adic versions; `WeierstrassDivision` does not exist. Write this in B9:
 * `σ ≢ 0` near each `a` (identity theorem, `X` connected); choose linear coordinates `(z',w)` with `σ(a',·) ≢ 0`, `δ` with `σ(a',ζ) ≠ 0` for `|ζ-a_n| = δ`, then `P'` with `σ ≠ 0` on `closure P' × {|ζ-a_n| = δ}`.
 * Power sums of the zeros of `σ(z',·)`: `p_m(z') = (2πi)⁻¹ ∮ ζ^m ∂_wσ/σ dζ`, holomorphic; `p_0 = d` is constant. This is `TauCeti.Analysis.Contour.Argument.PowerSum` (`sum_map_pow_zeroMultiset_eq_circleIntegral_fderiv`, `differentiableAt_sum_map_zeroMultiset`): **not compiled, but all its imports are**; the coordinator should compile it. Newton's identities give `W(z',w) = ∏(w - w_j(z'))` with holomorphic coefficients.
 * `u = σ/W := (2πi)⁻¹ ∮ σ/(W·(ζ-w)) dζ` is holomorphic without zeros and `σ = uW`.
 * Division: `q = (2πi)⁻¹ ∮ s/(W·(ζ-w)) dζ`, `r = s - qW = (2πi)⁻¹ ∮ (s/W)·(W(ζ)-W(w))/(ζ-w) dζ`, a polynomial in `w` of degree `< d` with holomorphic coefficients, linear in `s`, coefficients `≤ C sup|s|`, and `r = 0` when `s` is a multiple of `σ` (Cauchy). This gives `sup|r_i| ≤ C inf_q sup_{P_i}|s-qσ|`.
 The rest of (iii) is correct: Schwarz on polydiscs, `|g_{ij}^k| ≤ e^{Ck}`, `sup_{Ω'}|u| ≤ C sup_Ω|uσ|`, and `exists_holomorphic_near` with weight `|z|²`. Two details to write: the infimum need not be attained (use quotients with `N(s)+η`, `η → 0`), and the passage from `L²` to `sup` is applied to `q_l - h`, which is holomorphic, not to `q̃ - h`. `P_i` must lie in `B(c,2ρ)` of a chart where `closedBall c 4ρ` is allowed. Order of the constants: `m₀, R, c`; polydiscs; `C`; `Λ`; `k`.
**3. B1 has no proof.** It points to MR2956935, which `GUIDE_impl.md` forbids to copy. The shells (37) need an argument. Proposed text, with compiled modules:
 * `X` is complete, so `expDomain = univ` and each `y` is `exp_x v`, `‖v‖ = dist x y` (`Geodesic/Minimizing`: `exists_riemannianExp_eq_and_norm_eq_dist`). So the shell is contained in `exp_x {r ≤ ‖v‖ < r+t, ‖v‖ ≤ diam X}`.
 * `(x,v) ↦ exp_x v` is jointly smooth (`Geodesic/Flow/Basic`: `contMDiffOn_maximalGeodesic`, with `exp_x v = maximalGeodesic x v 1`) and `{‖v‖ ≤ diam X}` is compact in `TX`: `exp_x` is Lipschitz on this ball with a constant independent of `x`.
 * No injectivity: `LipschitzOnWith.hausdorffMeasure_image_le` with `μH[2n]`, and `V ≤ C μH[2n]` from the charts (`isAddHaarMeasure_hausdorffMeasure`, bi-Lipschitz charts, bounded density). So `V(shell) ≤ C((r+t)^{2n} - r^{2n}) ≤ C' t (r+t)^{2n-1}`.
 * `ball_le` is the case `r = 0` (`ball x 0 = ∅`). `le_ball`: `VolumeDensity/SmallBalls` (`IsCompact.exists_pos_exists_isOpen_superset_riemannianVolume_eball_lower_bound`) for `r ≤ R`, monotonicity for `R ≤ r ≤ diam X`. The same theorem is the lower half of `tendsto_volume_ball`; the upper half, uniform in `x`, is not in the library (`eventually_riemannianVolume_ball_bounds` is at a fixed centre): use the chart at `a`, where near `a` the distance is `(1±η)`-comparable to the norm of `T_aX` (`MetricBridge`) and the density is `(1±η)√det gram(a)`, and compactness.
**4. Unused hypotheses** (`GUIDE_impl.md` tells the implementer to stop on them; the linter reports them). All statements stay true, also for `n = 0`, where `X` has at most one point.
 * `hn : 1 ≤ n`: remove it from `exists_goodAtlas`, `HermitianLineBundle.isRegular`, `exists_normalCharts`, `NormalCharts.exists_localModel`, `NormalCharts.D_eq`, `IsPositive.exists_localModel`, `IsPositive.kernel_decay`, `IsSemipositive.exists_localModel`, and `IsVolume.tendsto_volume_ball`. Keep it in `volumeBounds` (for `n = 0` `shell_le` is false) and in `exists_section_pow_tensor_dual` (dimension count).
 * `IsSemipositive.exists_localModel`: remove `(hN : 1 ≤ N)`. The construction only uses `σ^{m₀}` and `k ≥ N m₀`.
 * `IsSemipositive.existsUnique_isCurvatureMeasure`: semipositivity is not used (`det H' = |det J|² det H` and `ENNReal.ofReal` commutes with the factor `≥ 0`). Replace by `theorem HermitianLineBundle.existsUnique_isCurvatureMeasure (L : HermitianLineBundle n X) : ∃! ν : Measure X, L.IsCurvatureMeasure ν`.
 * `exists_section_pow_tensor_dual`: remove `[Nonempty X]` (there is `x₀`). `V` and `hV` do not occur in the conclusion; they can go too, with `existsUnique_isVolume` in the proof.
**6. B9 (i): the injectivity argument is not valid as written.** `s` comes from an existence theorem and is not a linear function of `c`; an injective nonlinear map says nothing about the dimension. Fix: let `P` be the orthogonal projection on `H⁰` in `L²` of the metric. `c ↦ P(∑ c_y g_y)` is linear, `‖g - Pg‖ ≤ ‖g - s‖ ≤ ¼‖g‖` because `s ∈ H⁰`, so its kernel is `0`. The two-step correction itself is right: `θ = 1` on the supports of the `g_y`, `∂̄g₁ = (h-g)∂̄θ`, the error is `≤ (C_θ/(K₀ b)) e^{-cR²}‖g‖²`.

## Minor
**5. Section variables that a theorem does not use.** They are included automatically and `linter.unusedSectionVars` will report them when the `sorry` is removed; add before the freeze (all these lists elaborate). Write `R4` for `[IsManifold 𝓘(ℝ, Cn n) ∞ X] [RiemannianBundle …] [IsContMDiffRiemannianBundle …] [IsRiemannianManifold …]`.
 * `existsUnique_isVolume`, `isFiniteMeasure`: `omit [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in`; `isOpenPosMeasure`: also `[CompactSpace X]`; `volumeBounds`, `tendsto_volume_ball`: `[IsManifold 𝓘(ℂ, Cn n) ∞ X]`.
 * `exists_goodAtlas`: `[IsManifold 𝓘(ℂ, Cn n) ∞ X] [BorelSpace X]`.
 * `levi_pos`, `levi_nonneg`: `[CompactSpace X]`, `R4`, `[MeasurableSpace X] [BorelSpace X]`. `existsUnique_isCurvatureMeasure`: `R4`. `eq_withDensity`: `[IsRiemannianManifold …]`.
 * `exists_normalCharts`: `[CompactSpace X]`, `R4`, `[BorelSpace X]`. `NormalCharts.exists_localModel`: `R4`. `D_eq`: `[IsRiemannianManifold …]`.
**7. `Regular.lean`: make the local sub-mean value property public.** B8 (peak sections, decay) and B9 use (10) for functions that are holomorphic only near `x` (`g - s`, `v`), which `IsRegular.submean` does not give. Proposed statement, next to `abs_norm_sub_le_of_holomorphic` (true, by the same proof; `t ≤ r/(2√k)` keeps the integrand continuous on the closed ball):
```lean
theorem norm_rpow_le_of_holomorphic (n : ℕ) (B r p : ℝ) (hr : 0 < r) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : Cn n → ℝ) (a : Cn n), ContDiffOn ℝ ∞ φ (ball a r) →
      (∀ z ∈ ball a r, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ B) → ∀ k : ℕ, 1 ≤ k → ∀ f : Cn n → ℂ,
        DifferentiableOn ℂ f (ball a r) → ∀ t : ℝ, 0 < t → t ≤ r / (2 * √k) →
          (‖f a‖ * Real.exp (-k * φ a / 2)) ^ p ≤
            C / t ^ (2 * n) * ∫ z in ball a t, (‖f z‖ * Real.exp (-k * φ z / 2)) ^ p
```
**8. B5, choice of `ε`.** With `ε = energy(g^m)/N` one must stop when `energy(g^m) = 0` (then `g^m` is the section); the decay is `4^{-m}` if `K ≥ 8C₁`. With `ε = 2^{-m}energy(g)/N` the recursion is `E_{m+1} ≤ ¼(E_m + 2^{-m}E_0)` and the decay is `C 2^{-m}`, not `4^{-m}`. Both are enough.
**9. Library names.** Mathlib has `eventually_riemannianEDist_le_edist_extChartAt`, but not `eventually_edist_extChartAt_le…`; use `TauCeti…Riemannian.MetricBridge` (compiled): `exists_open_lipschitzOnWith_extChartAt` and `exists_open_edist_le_mul_edist_extChartAt_tangentSpace`. Montel is `TauCeti/Analysis/Complex/HolomorphicFunctions/Montel/Basic` (`TauCeti.montel`, compiled).
**10. B10.** Say how the derivatives of `T₀ x` are bounded uniformly in `x`: by `dist_le` a ball `B(0,r')`, `r'` independent of `x`, goes into one ball `4ρ` of a good atlas; Cauchy's estimate in that chart. The lower bound of the distance needs `surj` (the image contains a metric ball).
**11. Gluing without the real structure.** `exists_section_near` assumes only `IsManifold 𝓘(ℂ, Cn n) ∞ X`, and the real one is needed for `ContMDiffOn 𝓘(ℝ, Cn n)` of the charts. It follows (compiled):
```lean
example : IsManifold 𝓘(ℝ, Cn n) ∞ X := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' ↦ ?_
  have h := (contDiffGroupoid ∞ 𝓘(ℂ, Cn n)).compatible he he'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  exact h.1.restrict_scalars ℝ
```
**12. B9 (iv).** Instead of `σ^{m₀} = c(1+O(M/√k))` take `g = χ(√k z) f(√k z) e^{kq} c/σ^{m₀}`, exact near `x`. State that the constant depends on `x`, `σ`, `m₀`, but not on `M`.

## Points checked without objection
* **Local step.** On `B(3ρ)` `Ψ_R = ψ + Rκ`; outside `Ra ≥ K + C_ψ`; `κ((5ρ/2)²) > 0`; the gain of `FH.hormander` is `c⁻¹` with the same operator norm of `∂̄g`; `θg` is smooth because `supp θ ⊂ W`. `n = 0` is trivial.
* **Gluing.** `∂̄χ_l ≠ 0` only in `X_l(3ρ/2) ⊂ X_l(2ρ)`; the change of charts is through `V` (`A⁻¹ ≤ w ≤ A`), and the pointwise norm does not depend on the frame. So no compatibility between `X_l(3ρ/2)` and `B_j(3ρ)` is needed, and `C₁` depends on `𝒜` and `χ_l` only. `g (i j) ∘ (e j).symm` is smooth on `(e j).target ∩ (e j).symm⁻¹(U (i j))`, open and containing `closedBall (c j) (4ρ)`. All the integrals are over relatively compact sets. `E.ι` arbitrary and `N = 0` (`X = ∅`) are harmless.
* **Decay.** `v e^τ ⊥ H⁰` for `kφ+τ`, `∂̄(v e^τ) = e^τ(∂̄G + v∂̄τ)`, `|∂̄τ| ≤ Cε√k`, `|levi τ| ≤ Cεk`; the constants of the gluing theorem do not depend on the metric, so they are uniform in `y`.
* **Peak sections.** `M = k^{1/6}`, `k|ε| ≤ C`, the error `C/√k` is right.
* **Frame.** `fr₀^k · val s = g_{i,idx}^k s_{idx} e^{-kq} = s_i e^{-kq}`; `(L.pow k).idx x = L.idx x` by definition; `|fr₀| = e^{φ_i/2 - Re q}`.
* **`eq_withDensity`, `D_eq`.** `2ⁿn! det H/√det gram = 2ⁿn!/D = (1/(πⁿD))/criticalDensity`. `D` is determined by `hD`, independent of `i`, and continuous, so `withDensity` has no measurability problem.
* **Definitions with `chartAt`.** `TangentSpace` at `x` is read in the chart at `x`; `mfderiv` of `(chartAt a).symm` is the derivative of the change of charts, so `gram` is the Gram matrix of the coordinate fields. Changes of charts are holomorphic, so positivity, `IsHermitianMetric` and the Levi form do not depend on the choices.
* **Degenerate cases.** `X = ∅`; `n = 0`; `X` connected because the distance is finite; `K = ∅` in `NormalCharts`; negative `B`, `M` in `abs_norm_sub_le_of_holomorphic`.

## NOTEBOOK
Nothing to correct in the errata. Remark for item 4 of "Simplifications": the bigness of `L` is proved for `X` projective, without [Siu84].
