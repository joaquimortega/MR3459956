/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Fock.Basic
import FockHypersurfaces.Hormander
import FockHypersurfaces.Levi

/-!
# Uniqueness in the Bargmann–Fock space

A sampling sequence for `BF²(ℂⁿ)` is a uniqueness set for the entire functions of polynomial growth
with respect to `e^{|z|²/2}`, and there is a dual statement for interpolation sequences. As a
consequence there are no sequences that are both sampling and interpolation in `BF²(ℂⁿ)`, the result
of Ascensi, Feichtinger and Kaiblinger and of Gröchenig and Malinnikova that is quoted on p. 452.

## Implementation notes

* NOTEBOOK: the paper quotes the absence of simultaneous sampling and interpolation sequences; here
  there is a short proof from the two uniqueness lemmas.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology ComplexConjugate

namespace FM

variable {n : ℕ}

/-! ## Sums over separated sets -/

/-- The Gaussian sums over a separated set are bounded uniformly in the centre, with a constant that
depends only on the separation. -/
theorem exists_sum_exp_le {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ Γ : Set (Cn n), IsSep δ Γ → ∀ T : Finset (Cn n), ↑T ⊆ Γ → ∀ z,
      ∑ σ ∈ T, Real.exp (-c * ‖z - σ‖ ^ 2) ≤ S := by
  have hr : 0 < δ / 2 := half_pos hδ
  set V := volume.real (ball (0 : Cn n) (δ / 2)) with hV
  have hV0 : 0 < V :=
    ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne
  have hg : Integrable fun w : Cn n ↦ Real.exp (-(c / 2) * ‖w‖ ^ 2) :=
    integrable_exp_neg_mul_sq_norm (half_pos hc)
  set I := ∫ w : Cn n, Real.exp (-(c / 2) * ‖w‖ ^ 2)
  have : 0 ≤ I := integral_nonneg fun _ ↦ Real.exp_nonneg _
  refine ⟨Real.exp (c * (δ / 2) ^ 2) * I / V, by positivity, fun Γ hΓ T hT z ↦ ?_⟩
  have hgz : Integrable fun w : Cn n ↦ Real.exp (-(c / 2) * ‖z - w‖ ^ 2) := hg.comp_sub_left z
  have h1 : ∀ σ : Cn n, V * Real.exp (-c * ‖z - σ‖ ^ 2) ≤
      Real.exp (c * (δ / 2) ^ 2) *
        ∫ w in ball σ (δ / 2), Real.exp (-(c / 2) * ‖z - w‖ ^ 2) := by
    intro σ
    have hVσ : volume.real (ball σ (δ / 2)) = V := by
      rw [hV, Measure.addHaar_real_ball_center]
    rw [← integral_const_mul, ← hVσ, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
      (hgz.const_mul _).integrableOn measurableSet_ball fun w hw ↦ ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have h2 : ‖z - w‖ ≤ ‖z - σ‖ + δ / 2 := by
      have h3 := norm_sub_le_norm_sub_add_norm_sub z σ w
      rw [mem_ball, dist_comm, dist_eq_norm] at hw
      linarith
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (‖z - σ‖ - δ / 2)]
  have hdisj : (T : Set (Cn n)).Pairwise (Function.onFun Disjoint fun σ ↦ ball σ (δ / 2)) := by
    intro a ha b hb hab
    refine ball_disjoint_ball ?_
    rw [add_halves]
    exact hΓ a (hT ha) b (hT hb) hab
  have h5 : ∑ σ ∈ T, ∫ w in ball σ (δ / 2), Real.exp (-(c / 2) * ‖z - w‖ ^ 2) ≤ I := by
    rw [← integral_biUnion_finset T (fun _ _ ↦ measurableSet_ball) hdisj
      fun _ _ ↦ hgz.integrableOn]
    refine (setIntegral_le_integral hgz (.of_forall fun _ ↦ Real.exp_nonneg _)).trans_eq ?_
    exact integral_sub_left_eq_self (fun w ↦ Real.exp (-(c / 2) * ‖w‖ ^ 2)) volume z
  rw [le_div_iff₀ hV0, mul_comm, Finset.mul_sum]
  refine (Finset.sum_le_sum fun σ _ ↦ h1 σ).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h5 (Real.exp_nonneg _)

/-- The volume of a ball of `ℂⁿ`. -/
private theorem volume_real_ball_eq (x : Cn n) {s : ℝ} (hs : 0 < s) :
    volume.real (ball x s) = s ^ (2 * n) * volume.real (ball (0 : Cn n) 1) := by
  have hdim : Module.finrank ℝ (Cn n) = 2 * n := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  have h := Measure.addHaar_ball_mul_of_pos volume x hs 1
  rw [mul_one, hdim] at h
  rw [measureReal_def, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hs.le _),
    measureReal_def]

/-- The number of points of a separated set in a ball grows at most like the volume. -/
theorem exists_card_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Γ : Set (Cn n), IsSep δ Γ → ∀ R : ℝ, 1 ≤ R → ∀ T : Finset (Cn n),
      ↑T ⊆ Γ → (∀ σ ∈ T, ‖σ‖ ≤ R) → (T.card : ℝ) ≤ B * R ^ (2 * n) := by
  have hr : 0 < δ / 2 := half_pos hδ
  refine ⟨((1 + δ / 2) / (δ / 2)) ^ (2 * n), by positivity, fun Γ hΓ R hR T hT hTR ↦ ?_⟩
  have hV0 : 0 < volume.real (ball (0 : Cn n) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hdisj : (T : Set (Cn n)).Pairwise (Function.onFun Disjoint fun σ ↦ ball σ (δ / 2)) := by
    intro a ha b hb hab
    refine ball_disjoint_ball ?_
    rw [add_halves]
    exact hΓ a (hT ha) b (hT hb) hab
  have h1 : ∑ σ ∈ T, volume.real (ball σ (δ / 2)) ≤ volume.real (ball (0 : Cn n) (R + δ / 2)) := by
    rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)
      fun _ _ ↦ measure_ball_lt_top.ne]
    refine measureReal_mono (iUnion₂_subset fun σ hσ ↦ ball_subset_ball' ?_) measure_ball_lt_top.ne
    rw [dist_zero_right]
    linarith [hTR σ hσ]
  have h3 := volume_real_ball_eq (0 : Cn n) (s := R + δ / 2) (by positivity)
  rw [h3, Finset.sum_congr rfl fun σ _ ↦ volume_real_ball_eq σ hr, Finset.sum_const,
    nsmul_eq_mul, ← mul_assoc] at h1
  have h2 := le_of_mul_le_mul_right h1 hV0
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hr _), ← mul_pow]
  refine h2.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  nlinarith

/-! ## The iteration and the cut-off -/

/-- A nonnegative nondecreasing function of polynomial growth that satisfies
`m R ≤ A R⁻² m (3 R) + e R` with a small error `e` vanishes. -/
private theorem eq_zero_of_iterate {m e : ℝ → ℝ} {A B : ℝ} {k : ℕ} (hA : 0 ≤ A)
    (hm0 : ∀ R, 0 ≤ m R) (hmono : Monotone m) (hgrow : ∀ R, 1 ≤ R → m R ≤ B * R ^ k)
    (hrec : ∀ R, 1 ≤ R → m R ≤ A / R ^ 2 * m (3 * R) + e R)
    (he : ∀ c : ℝ, 1 ≤ c → Tendsto (fun R ↦ e (c * R)) atTop (𝓝 0)) (R : ℝ) : m R = 0 := by
  have hstep : ∀ j : ℕ, ∀ R, 1 ≤ R → m R ≤ A ^ j / R ^ (2 * j) * m (3 ^ j * R) +
      ∑ i ∈ Finset.range j, A ^ i * |e (3 ^ i * R)| := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro R hR
      have h3 : (1 : ℝ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
      have h3R : 1 ≤ 3 ^ j * R := one_le_mul_of_one_le_of_one_le h3 hR
      have hR0 : 0 < R := one_pos.trans_le hR
      have h1 := hrec _ h3R
      rw [show (3 : ℝ) * (3 ^ j * R) = 3 ^ (j + 1) * R by ring] at h1
      have h2 : A / (3 ^ j * R) ^ 2 ≤ A / R ^ 2 := by
        gcongr
        exact le_mul_of_one_le_left hR0.le h3
      have h4 : m (3 ^ j * R) ≤ A / R ^ 2 * m (3 ^ (j + 1) * R) + |e (3 ^ j * R)| :=
        h1.trans (add_le_add (mul_le_mul_of_nonneg_right h2 (hm0 _)) (le_abs_self _))
      have h5 : A ^ j / R ^ (2 * j) * |e (3 ^ j * R)| ≤ A ^ j * |e (3 ^ j * R)| :=
        mul_le_mul_of_nonneg_right
          (div_le_self (pow_nonneg hA _) (one_le_pow₀ hR)) (abs_nonneg _)
      refine (ih R hR).trans ?_
      rw [Finset.sum_range_succ]
      have h6 := mul_le_mul_of_nonneg_left h4
        (div_nonneg (pow_nonneg hA j) (pow_nonneg hR0.le (2 * j)))
      have h7 : A ^ j / R ^ (2 * j) * (A / R ^ 2 * m (3 ^ (j + 1) * R)) =
          A ^ (j + 1) / R ^ (2 * (j + 1)) * m (3 ^ (j + 1) * R) := by
        rw [mul_add, mul_one, pow_add, pow_succ]
        field_simp
        ring
      rw [mul_add, h7] at h6
      linarith
  have hlim : Tendsto (fun R : ℝ ↦ A ^ (k + 1) * B * (3 ^ (k + 1)) ^ k / R ^ (k + 2) +
      ∑ i ∈ Finset.range (k + 1), A ^ i * |e (3 ^ i * R)|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ A ^ (k + 1) * B * (3 ^ (k + 1)) ^ k / R ^ (k + 2)) atTop
        (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
    have h2 := tendsto_finsetSum (Finset.range (k + 1)) fun i _ ↦
      ((he (3 ^ i) (one_le_pow₀ (by norm_num))).abs.const_mul (A ^ i))
    simpa using h1.add h2
  refine le_antisymm (ge_of_tendsto hlim ?_) (hm0 R)
  filter_upwards [eventually_ge_atTop (max R 1)] with S hS
  have hS1 : 1 ≤ S := (le_max_right _ _).trans hS
  have : 0 < S := one_pos.trans_le hS1
  refine (hmono ((le_max_left _ _).trans hS)).trans ((hstep (k + 1) S hS1).trans ?_)
  refine add_le_add ?_ le_rfl
  have h3 := hgrow (3 ^ (k + 1) * S)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hS1)
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
  rw [show 2 * (k + 1) = k + (k + 2) by ring, pow_add S, mul_pow]
  field_simp

/-- Cut-off functions at scale `R`, with gradient of order `1 / R`. -/
private theorem exists_cutoff :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 0 < R → ∃ ψ : Cn n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      (∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1) ∧ (∀ z, ‖z‖ ≤ R → ψ z = 1) ∧ (∀ z, 2 * R ≤ ‖z‖ → ψ z = 0) ∧
      (∀ z, ‖fderiv ℝ ψ z‖ ≤ K / R) ∧ (∀ z, 2 * R < ‖z‖ → fderiv ℝ ψ z = 0) ∧
      ∀ z w, |ψ z - ψ w| ≤ K / R * ‖z - w‖ := by
  let χ : ContDiffBump (0 : Cn n) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ := χ.contDiff
  obtain ⟨K, hK⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hχ.continuous_fderiv (by simp))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  refine ⟨K, hK0, fun R hR ↦ ?_⟩
  set ψ : Cn n → ℝ := fun z ↦ χ (R⁻¹ • z)
  have hnorm : ∀ z : Cn n, ‖R⁻¹ • z‖ = ‖z‖ / R := fun z ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_eq_div]
  have hψs : ContDiff ℝ (⊤ : ℕ∞) ψ := hχ.comp (contDiff_const_smul _)
  have h0 : ∀ z, 2 * R ≤ ‖z‖ → ψ z = 0 := fun z hz ↦
    χ.zero_of_le_dist (by
      rw [dist_zero_right, hnorm]
      exact (le_div_iff₀ hR).2 hz)
  have hd : ∀ z, ‖fderiv ℝ ψ z‖ ≤ K / R := by
    intro z
    have h : HasFDerivAt ψ ((fderiv ℝ χ (R⁻¹ • z)).comp
        (R⁻¹ • ContinuousLinearMap.id ℝ (Cn n))) z :=
      ((hχ.differentiable (by simp)) _).hasFDerivAt.comp z
        ((hasFDerivAt_id z).const_smul R⁻¹)
    rw [h.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [div_eq_mul_inv]
    refine mul_le_mul (hK _) ?_ (norm_nonneg _) hK0
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hR.le) fun v ↦ ?_
    simp [norm_smul, abs_of_pos hR]
  refine ⟨ψ, hψs, fun z ↦ ⟨χ.nonneg, χ.le_one⟩, fun z hz ↦ ?_, h0, hd, fun z hz ↦ ?_,
    fun z w ↦ ?_⟩
  · refine χ.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, hnorm]
    exact (div_le_one hR).2 hz
  · have : ψ =ᶠ[𝓝 z] fun _ ↦ 0 :=
      (continuous_norm.continuousAt.eventually_const_lt hz).mono fun w hw ↦ h0 w hw.le
    rw [this.fderiv_eq]
    simp
  · exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ (hψs.differentiable (by simp)) x) (fun x _ ↦ hd x) (mem_univ w) (mem_univ z)

/-! ## Uniqueness -/

/-- The integrals over the disjoint balls around the points of a separated set add up to at most the
integral. -/
private theorem tsum_setLIntegral_ball_le {δ r : ℝ} (hδ : 0 < δ) (hr : r ≤ δ / 2)
    {Γ : Set (Cn n)} (hΓ : IsSep δ Γ) (g : Cn n → ℝ≥0∞) :
    ∑' σ : Γ, ∫⁻ z in ball (σ : Cn n) r, g z ≤ ∫⁻ z, g z := by
  have : Countable Γ := (hΓ.countable hδ).to_subtype
  have hdisj : Pairwise (Function.onFun Disjoint fun σ : Γ ↦ ball (σ : Cn n) r) := by
    intro a b hab
    refine ball_disjoint_ball ?_
    have := hΓ a a.property b b.property (Subtype.coe_injective.ne hab)
    linarith
  rw [← lintegral_iUnion (fun _ ↦ measurableSet_ball) hdisj]
  exact setLIntegral_le_lintegral _ _

/-- `∂̄` of the product of a real function and a holomorphic function. -/
private theorem norm_conjWirtingerDeriv_mul_le {ψ : Cn n → ℝ} {f : Cn n → ℂ} {z : Cn n}
    (hψ : DifferentiableAt ℝ ψ z) (hf : DifferentiableAt ℂ f z) :
    ‖TauCeti.conjWirtingerDeriv (fun y ↦ (ψ y : ℂ) * f y) z‖ ≤ ‖fderiv ℝ ψ z‖ * ‖f z‖ := by
  have h : HasFDerivAt (𝕜 := ℝ) (fun y ↦ (ψ y : ℂ) * f y)
      ((ψ z : ℂ) • (fderiv ℂ f z).restrictScalars ℝ +
        f z • Complex.ofRealCLM.comp (fderiv ℝ ψ z)) z :=
    (Complex.ofRealCLM.hasFDerivAt.comp z hψ.hasFDerivAt).mul
      (hf.hasFDerivAt.restrictScalars ℝ)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv : TauCeti.conjWirtingerDeriv (fun y ↦ (ψ y : ℂ) * f y) z v =
      (2 : ℂ)⁻¹ * (f z * ((fderiv ℝ ψ z v : ℂ) +
        Complex.I * (fderiv ℝ ψ z (Complex.I • v) : ℂ))) := by
    rw [TauCeti.conjWirtingerDeriv_apply, h.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, map_smul, smul_eq_mul]
    linear_combination ((2 : ℂ)⁻¹ * (ψ z : ℂ) * fderiv ℂ f z v) * Complex.I_sq
  have h1 : ‖(fderiv ℝ ψ z v : ℂ)‖ ≤ ‖fderiv ℝ ψ z‖ * ‖v‖ := by
    rw [Complex.norm_real]
    exact (fderiv ℝ ψ z).le_opNorm v
  have h2 : ‖Complex.I * (fderiv ℝ ψ z (Complex.I • v) : ℂ)‖ ≤ ‖fderiv ℝ ψ z‖ * ‖v‖ := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    refine ((fderiv ℝ ψ z).le_opNorm _).trans_eq ?_
    rw [norm_smul, Complex.norm_I, one_mul]
  rw [hv, norm_mul, norm_mul, norm_inv, Complex.norm_two]
  have h3 := (norm_add_le _ _).trans (add_le_add h1 h2)
  have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg (f z))
  linarith

/-- The solution of the `∂̄`-equation that corrects the cut-off `ψ f`, by Hörmander's theorem. -/
private theorem exists_dbar_correction {ψ : Cn n → ℝ} {f : Cn n → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hf : Differentiable ℂ f) {G : Cn n → ℝ} (hG : Integrable G)
    (hle : ∀ z, (‖fderiv ℝ ψ z‖ * ‖f z‖) ^ 2 * Real.exp (-‖z‖ ^ 2) ≤ G z) :
    ∃ u : Cn n → ℂ, Continuous u ∧ Differentiable ℂ (fun z ↦ (ψ z : ℂ) * f z - u z) ∧
      Integrable (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) ∧
      ∫ z, ‖u z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) ≤ ∫ z, G z := by
  have hfs : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_iff_contDiffAt.2 fun x ↦
    ((hf.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ x
      (mem_univ _)).contDiffAt).restrict_scalars ℝ
  have hh : ContDiff ℝ (⊤ : ℕ∞) fun z ↦ (ψ z : ℂ) * f z :=
    (Complex.ofRealCLM.contDiff.comp hψ).mul hfs
  have hg := FH.isClosedForm_dbar hh
  set g := TauCeti.conjWirtingerDeriv fun z ↦ (ψ z : ℂ) * f z
  have hgle : ∀ z, ‖g z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) ≤ G z := fun z ↦ by
    refine le_trans ?_ (hle z)
    gcongr
    exact norm_conjWirtingerDeriv_mul_le ((hψ.differentiable (by simp)) z) (hf z)
  have hgc : Continuous g := hg.contDiff.continuous
  have hgint : Integrable fun z ↦ ‖g z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) := by
    refine hG.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hgle z
  have hlevi : ∀ z v : Cn n, 1 * ‖v‖ ^ 2 ≤ FH.levi (fun x : Cn n ↦ ‖x‖ ^ 2) z v := fun z v ↦ by
    have := FH.levi_norm_sub_sq 0 z v
    simp only [sub_zero] at this
    rw [this, one_mul]
  obtain ⟨u, hu, hdu, hui, hub⟩ := FH.hormander (contDiff_norm_sq ℝ) one_pos hlevi hg hgint
  refine ⟨u, hu.continuous, ?_, hui, ?_⟩
  · exact FH.differentiable_sub_of_conjWirtingerDeriv_eq (hh.differentiable (by simp))
      (hu.differentiable (by simp)) fun z ↦ (hdu z).symm
  · rw [inv_one, one_mul] at hub
    exact hub.trans (integral_mono hgint hG hgle)

private theorem norm_sub_sq_le_two (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- The values of the corrected function `ψ f - u` at the points of `Γ`, where `f` vanishes, are
controlled by the mass of `f`. -/
private theorem fockSum_correction_le {Γ : Set (Cn n)} {δ r C R K m : ℝ} (hδ : 0 < δ)
    (hs : IsSep δ Γ) (hrδ : r ≤ δ / 2) (hr1 : r ≤ 1) (hC : 0 < C)
    (hsub : ∀ (f : Cn n → ℂ) (a : Cn n), DifferentiableOn ℂ f (ball a r) →
      ENNReal.ofReal (‖f a‖ ^ 2 * Real.exp (-‖a‖ ^ 2)) ≤ ENNReal.ofReal C *
        ∫⁻ z in ball a r, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)))
    {f u : Cn n → ℂ} {ψ : Cn n → ℝ} (hR : 1 ≤ R) (hK : 0 ≤ K) (hf : Differentiable ℂ f)
    (h0 : ∀ σ ∈ Γ, f σ = 0) (hF : Differentiable ℂ fun z ↦ (ψ z : ℂ) * f z - u z)
    (hψ0 : ∀ z, 2 * R ≤ ‖z‖ → ψ z = 0) (hψlip : ∀ z w, |ψ z - ψ w| ≤ K / R * ‖z - w‖)
    (hWi : Integrable ((ball (0 : Cn n) (3 * R)).indicator
      fun z ↦ ‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)))
    (hWint : ∫ z, (ball (0 : Cn n) (3 * R)).indicator
      (fun z ↦ ‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) z = m)
    (hui : Integrable fun z ↦ ‖u z‖ ^ 2 * Real.exp (-‖z‖ ^ 2))
    (hub : ∫ z, ‖u z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) ≤ (K / R) ^ 2 * m) :
    fockSum Γ (fun z ↦ (ψ z : ℂ) * f z - u z) ≤
      ENNReal.ofReal (C * (4 * (K / R) ^ 2 * m)) := by
  have : 0 < R := one_pos.trans_le hR
  set w : Cn n → ℝ := fun z ↦ ‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)
  have hw0 : ∀ z, 0 ≤ w z := fun z ↦ by positivity
  set W := (ball (0 : Cn n) (3 * R)).indicator w with hW
  have hW0 : ∀ z, 0 ≤ W z := indicator_nonneg fun z _ ↦ hw0 z
  set k := (K / R) ^ 2
  have hk0 : 0 ≤ k := sq_nonneg _
  set F : Cn n → ℂ := fun z ↦ (ψ z : ℂ) * f z - u z with hFdef
  set G : Cn n → ℝ := fun z ↦ 2 * (‖u z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) + 2 * k * W z with hG
  have hGi : Integrable G := (hui.const_mul 2).add (hWi.const_mul (2 * k))
  have hG0 : ∀ z, 0 ≤ G z := fun z ↦
    add_nonneg (by positivity) (mul_nonneg (by positivity) (hW0 z))
  have hGint : ∫ z, G z ≤ 4 * k * m := by
    rw [hG, integral_add (hui.const_mul 2) (hWi.const_mul (2 * k)), integral_const_mul,
      integral_const_mul, hWint]
    linarith
  have hpt : ∀ σ ∈ Γ, ENNReal.ofReal (‖F σ‖ ^ 2 * Real.exp (-‖σ‖ ^ 2)) ≤
      ENNReal.ofReal C * ∫⁻ z in ball σ r, ENNReal.ofReal (G z) := by
    intro σ hσ
    set H : Cn n → ℂ := fun z ↦ (ψ σ : ℂ) * f z - F z with hH
    have hHd : Differentiable ℂ H := (hf.const_mul _).sub hF
    have hHσ : ‖H σ‖ = ‖F σ‖ := by simp [hH, h0 σ hσ]
    rw [← hHσ]
    refine (hsub H σ hHd.differentiableOn).trans (mul_le_mul_right ?_ _)
    refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
    have hzσ : ‖z - σ‖ < r := mem_ball_iff_norm.1 hz
    have hHz : H z = u z - ((ψ z : ℂ) - (ψ σ : ℂ)) * f z := by
      simp only [hH, hFdef]
      ring
    have h1 : ‖((ψ z : ℂ) - (ψ σ : ℂ)) * f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) ≤ k * W z := by
      rcases lt_or_ge ‖z‖ (3 * R) with hz' | hz'
      · rw [hW, indicator_of_mem (mem_ball_zero_iff.2 hz'), norm_mul, mul_pow, mul_assoc]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (hw0 z)
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact (hψlip z σ).trans (mul_le_of_le_one_right (by positivity)
          (hzσ.le.trans hr1))
      · have h2 : 2 * R ≤ ‖σ‖ := by
          have := norm_le_norm_add_norm_sub' z σ
          have := hzσ.trans_le hr1
          linarith
        rw [hψ0 z (by linarith), hψ0 σ h2]
        simpa using mul_nonneg hk0 (hW0 z)
    have h3 := mul_le_mul_of_nonneg_right (norm_sub_sq_le_two (u z) (((ψ z : ℂ) - (ψ σ : ℂ)) * f z))
      (Real.exp_nonneg (-‖z‖ ^ 2))
    rw [hHz]
    simp only [hG]
    linarith
  refine (tsum_le_tsum (fun σ : Γ ↦ hpt σ σ.property)).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul hC.le]
  refine mul_le_mul_right ((tsum_setLIntegral_ball_le hδ hrδ hs _).trans ?_) _
  rw [← ofReal_integral_eq_lintegral_ofReal hGi (.of_forall hG0)]
  exact ENNReal.ofReal_le_ofReal hGint

/-- The key estimate: the mass of `f` in a ball is small compared with the mass in the ball of
triple radius. -/
private theorem exists_setIntegral_le {Γ : Set (Cn n)} (hΓ : IsFockSampling Γ) {δ : ℝ} (hδ : 0 < δ)
    (hs : IsSep δ Γ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f : Cn n → ℂ, Differentiable ℂ f → (∀ σ ∈ Γ, f σ = 0) → ∀ R : ℝ, 1 ≤ R →
      ∫ z in ball (0 : Cn n) R, ‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) ≤
        A / R ^ 2 * ∫ z in ball (0 : Cn n) (3 * R), ‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) := by
  obtain ⟨Cs, hCs, hsamp⟩ := hΓ
  obtain ⟨K, hK, hcut⟩ := exists_cutoff (n := n)
  set r := min (δ / 2) 1
  have hr : 0 < r := lt_min (half_pos hδ) one_pos
  obtain ⟨C, hC, hsub⟩ := exists_norm_sq_le_setLIntegral (n := n) hr
  refine ⟨(8 * Cs.toReal * C + 2) * K ^ 2, by positivity, fun f hf h0 R hR ↦ ?_⟩
  have hR0 : 0 < R := one_pos.trans_le hR
  set w : Cn n → ℝ := fun z ↦ ‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) with hw
  have hw0 : ∀ z, 0 ≤ w z := fun z ↦ by positivity
  have hfc := hf.continuous
  have hwc : Continuous w := by fun_prop
  set m := ∫ z in ball (0 : Cn n) (3 * R), w z
  have : 0 ≤ m := integral_nonneg hw0
  set W := (ball (0 : Cn n) (3 * R)).indicator w with hW
  have hWi : Integrable W := (integrable_indicator_iff measurableSet_ball).2
    ((hwc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    ball_subset_closedBall)
  have hWint : ∫ z, W z = m := integral_indicator measurableSet_ball
  have hW0 : ∀ z, 0 ≤ W z := indicator_nonneg fun z _ ↦ hw0 z
  obtain ⟨ψ, hψ, hψ01, hψ1, hψ0, hDψ, hDψ0, hψlip⟩ := hcut R hR0
  set k := (K / R) ^ 2 with hk
  have hk0 : 0 ≤ k := sq_nonneg _
  obtain ⟨u, -, hF, hui, hub⟩ := exists_dbar_correction hψ hf (hWi.const_mul k) fun z ↦ by
    rcases lt_or_ge ‖z‖ (3 * R) with hz | hz
    · rw [hW, indicator_of_mem (mem_ball_zero_iff.2 hz), mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hDψ z) 2) (hw0 z)
    · rw [hDψ0 z (by linarith), norm_zero, zero_mul]
      simpa using mul_nonneg hk0 (hW0 z)
  rw [integral_const_mul, hWint] at hub
  set F : Cn n → ℂ := fun z ↦ (ψ z : ℂ) * f z - u z with hFdef
  have hFc := hF.continuous
  have hψf : ∀ z, ‖(ψ z : ℂ) * f z‖ ≤ ‖f z‖ := fun z ↦ by
    rw [norm_mul, Complex.norm_of_nonneg (hψ01 z).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hψ01 z).2
  have hFi : Integrable fun z ↦ ‖F z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) := by
    have h1 : Integrable fun z ↦ ((ball (0 : Cn n) (3 * R)).indicator w z) * 2 +
        2 * (‖u z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) := (hWi.mul_const 2).add (hui.const_mul 2)
    refine h1.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h2 : ‖(ψ z : ℂ) * f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) ≤ W z := by
      rcases lt_or_ge ‖z‖ (3 * R) with hz | hz
      · rw [hW, indicator_of_mem (mem_ball_zero_iff.2 hz)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hψf z) 2)
          (Real.exp_nonneg _)
      · rw [hψ0 z (by linarith)]
        simpa using hW0 z
    have h3 := mul_le_mul_of_nonneg_right (norm_sub_sq_le_two ((ψ z : ℂ) * f z) (u z))
      (Real.exp_nonneg (-‖z‖ ^ 2))
    rw [hW] at h2
    simp only [hFdef]
    linarith
  have hsum : fockSum Γ F ≤ ENNReal.ofReal (C * (4 * k * m)) :=
    fockSum_correction_le hδ hs (min_le_left _ _) (min_le_right _ _) hC hsub hR hK hf h0 hF hψ0
      hψlip hWi hWint hui hub
  have hFsq : fockSq F = ENNReal.ofReal (∫ z, ‖F z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) :=
    (ofReal_integral_eq_lintegral_ofReal hFi (.of_forall fun z ↦ by positivity)).symm
  have hFle : ∫ z, ‖F z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) ≤ Cs.toReal * (C * (4 * k * m)) := by
    have h := (hsamp F hF (hFsq ▸ ENNReal.ofReal_ne_top)).1.trans (mul_le_mul_right hsum _)
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top hCs ENNReal.ofReal_ne_top) h
    rwa [hFsq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg fun z ↦ by positivity),
      ENNReal.toReal_ofReal (by positivity)] at h'
  have hfin : ∫ z in ball (0 : Cn n) R, w z ≤
      2 * (∫ z, ‖F z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) +
        2 * ∫ z, ‖u z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) := by
    have h1 : Integrable fun z ↦ 2 * (‖F z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) +
        2 * (‖u z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) := (hFi.const_mul 2).add (hui.const_mul 2)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hFi.const_mul 2)
      (hui.const_mul 2)]
    refine (setIntegral_mono_on ((hwc.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall) h1.integrableOn
      measurableSet_ball fun z hz ↦ ?_).trans
      (setIntegral_le_integral h1 (.of_forall fun z ↦ by positivity))
    have h2 : f z = F z - -u z := by
      simp only [hFdef, hψ1 z (mem_ball_zero_iff.1 hz).le]
      push_cast
      ring
    have h3 := mul_le_mul_of_nonneg_right (norm_sub_sq_le_two (F z) (-u z))
      (Real.exp_nonneg (-‖z‖ ^ 2))
    rw [← h2, norm_neg] at h3
    simp only [hw]
    linarith
  refine hfin.trans ?_
  have hfinal : (8 * Cs.toReal * C + 2) * K ^ 2 / R ^ 2 * m =
      2 * (Cs.toReal * (C * (4 * k * m))) + 2 * (k * m) := by
    rw [hk, div_pow]
    ring
  rw [hfinal]
  gcongr

/-- A sampling sequence is a uniqueness set for functions of polynomial growth. -/
theorem IsFockSampling.eq_zero {Γ : Set (Cn n)} (hΓ : IsFockSampling Γ) {δ : ℝ} (hδ : 0 < δ)
    (hs : IsSep δ Γ) {f : Cn n → ℂ} (hf : Differentiable ℂ f) {C : ℝ} {N : ℕ}
    (hC : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ N * Real.exp (‖z‖ ^ 2 / 2)) (h0 : ∀ σ ∈ Γ, f σ = 0) :
    f = 0 := by
  obtain ⟨A, hA, hrec⟩ := exists_setIntegral_le hΓ hδ hs
  set w : Cn n → ℝ := fun z ↦ ‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) with hw
  have hw0 : ∀ z, 0 ≤ w z := fun z ↦ by positivity
  have hfc := hf.continuous
  have hwc : Continuous w := by fun_prop
  have hwi : ∀ R, IntegrableOn w (ball (0 : Cn n) R) := fun R ↦
    (hwc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  set V := volume.real (ball (0 : Cn n) 1) with hV
  have hgrow : ∀ R : ℝ, 1 ≤ R →
      ∫ z in ball (0 : Cn n) R, w z ≤ C ^ 2 * 2 ^ (2 * N) * V * R ^ (2 * N + 2 * n) := by
    intro R hR
    have hR0 : 0 < R := one_pos.trans_le hR
    have hb : ∀ z ∈ ball (0 : Cn n) R, w z ≤ C ^ 2 * (2 * R) ^ (2 * N) := by
      intro z hz
      have h1 : ‖f z‖ ≤ C * (2 * R) ^ N * Real.exp (‖z‖ ^ 2 / 2) := by
        refine (hC z).trans ?_
        gcongr
        linarith [mem_ball_zero_iff.1 hz]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : Real.exp (‖z‖ ^ 2 / 2) ^ 2 * Real.exp (-‖z‖ ^ 2) = 1 := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_zero]
        congr 1
        push_cast
        ring
      refine (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)).trans_eq ?_
      rw [mul_pow, mul_assoc, h3, mul_one, mul_pow, ← pow_mul, mul_comm N]
    refine (setIntegral_mono_on (hwi R) (integrableOn_const measure_ball_lt_top.ne)
      measurableSet_ball hb).trans_eq ?_
    rw [setIntegral_const, volume_real_ball_eq 0 hR0, smul_eq_mul, mul_pow, pow_add, hV]
    ring
  have hzero := eq_zero_of_iterate (m := fun R ↦ ∫ z in ball (0 : Cn n) R, w z) (e := fun _ ↦ 0)
    hA (fun R ↦ integral_nonneg hw0)
    (fun a b hab ↦ setIntegral_mono_set (hwi b) (.of_forall hw0)
      (.of_forall fun _ hx ↦ ball_subset_ball hab hx))
    hgrow (fun R hR ↦ by simpa using hrec f hf h0 R hR) fun _ _ ↦ tendsto_const_nhds
  funext x
  have h1 := (setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall hw0) (hwi (‖x‖ + 1))).1
    (hzero _)
  have h2 := Measure.eqOn_open_of_ae_eq h1 isOpen_ball hwc.continuousOn continuousOn_const
  have h3 : w x = 0 := h2 (mem_ball_zero_iff.2 (lt_add_one _))
  simpa [hw, (Real.exp_pos _).ne'] using h3

/-! ## The dual statement -/

/-- The normalized kernel at `σ`. -/
private noncomputable def fockKernel (σ z : Cn n) : ℂ :=
  Complex.exp (inner ℂ σ z - ((‖σ‖ ^ 2 / 2 : ℝ) : ℂ))

private theorem norm_fockKernel_sq (σ z : Cn n) :
    ‖fockKernel σ z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) = Real.exp (-‖z - σ‖ ^ 2) := by
  have h : ‖z - σ‖ ^ 2 = ‖z‖ ^ 2 - 2 * (inner ℂ σ z).re + ‖σ‖ ^ 2 := by
    have h1 : (inner ℂ z σ).re = (inner ℂ σ z).re := inner_re_symm (𝕜 := ℂ) z σ
    rw [norm_sub_sq (𝕜 := ℂ)]
    simp only [RCLike.re_to_complex, h1]
  rw [fockKernel, Complex.norm_exp, ← Real.exp_natCast_mul, ← Real.exp_add, h]
  congr 1
  simp only [Complex.sub_re, Complex.ofReal_re]
  push_cast
  ring

private theorem norm_fockKernel_mul (σ z : Cn n) :
    ‖fockKernel σ z‖ * Real.exp (-‖z‖ ^ 2 / 2) = Real.exp (-‖z - σ‖ ^ 2 / 2) := by
  have h := congrArg Real.sqrt (norm_fockKernel_sq σ z)
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), ← Real.exp_half,
    ← Real.exp_half] at h

/-- The pairing of a function of `BF²` with a finite combination of normalized kernels. -/
private theorem integral_mul_conj_sum_kernel {g : Cn n → ℂ} (hg : Differentiable ℂ g)
    (hg2 : fockSq g ≠ ⊤) (b : Cn n → ℂ) (T : Finset (Cn n))
    (hb : ∀ σ ∈ T, g σ * Real.exp (-‖σ‖ ^ 2 / 2) = b σ) :
    ∫ z, g z * conj (∑ σ ∈ T, b σ * fockKernel σ z) * Real.exp (-‖z‖ ^ 2) =
      ((Real.pi ^ n * ∑ σ ∈ T, ‖b σ‖ ^ 2 : ℝ) : ℂ) := by
  have hgc := hg.continuous
  have hgi : Integrable fun z ↦ ‖g z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) := by
    refine ⟨Continuous.aestronglyMeasurable (by fun_prop), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun z ↦ by positivity)]
    exact hg2.lt_top
  set P : Cn n → Cn n → ℂ := fun σ z ↦
    g z * Complex.exp (inner ℂ z σ) * Real.exp (-‖z‖ ^ 2) * Real.exp (-‖σ‖ ^ 2 / 2)
  have hPn : ∀ σ z, ‖P σ z‖ = ‖g z‖ * ‖fockKernel σ z‖ * Real.exp (-‖z‖ ^ 2) := by
    intro σ z
    have h1 : (inner ℂ z σ).re = (inner ℂ σ z).re := inner_re_symm (𝕜 := ℂ) z σ
    simp only [P, fockKernel, norm_mul, Complex.norm_exp, Complex.norm_of_nonneg
      (Real.exp_nonneg _), Complex.sub_re, Complex.ofReal_re, h1]
    rw [sub_eq_add_neg, Real.exp_add, neg_div]
    ring
  have hPi : ∀ σ, Integrable (P σ) := by
    intro σ
    have h1 : Integrable fun z ↦ ‖g z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) + Real.exp (-‖z - σ‖ ^ 2) := by
      refine hgi.add ?_
      have := (integrable_exp_neg_mul_sq_norm (n := n) one_pos).comp_sub_right σ
      simpa only [neg_one_mul] using this
    refine h1.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun z ↦ ?_)
    rw [hPn, ← norm_fockKernel_sq σ z, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    nlinarith [sq_nonneg (‖g z‖ - ‖fockKernel σ z‖), norm_nonneg (g z),
      norm_nonneg (fockKernel σ z)]
  have hsum : ∀ z, g z * conj (∑ σ ∈ T, b σ * fockKernel σ z) * Real.exp (-‖z‖ ^ 2) =
      ∑ σ ∈ T, conj (b σ) * P σ z := by
    intro z
    simp only [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have h2 : conj (fockKernel σ z) =
        Complex.exp (inner ℂ z σ) * Real.exp (-‖σ‖ ^ 2 / 2) := by
      rw [fockKernel, ← Complex.exp_conj, map_sub, inner_conj_symm, Complex.conj_ofReal,
        Complex.ofReal_exp, ← Complex.exp_add, sub_eq_add_neg, neg_div, Complex.ofReal_neg]
    rw [map_mul, h2]
    simp only [P]
    ring
  simp only [hsum]
  rw [integral_finsetSum _ fun σ _ ↦ (hPi σ).const_mul _, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have h1 : ∫ z, P σ z = (Real.pi : ℂ) ^ n * g σ * Real.exp (-‖σ‖ ^ 2 / 2) := by
    rw [← fock_reproducing hg hg2 σ, ← integral_mul_const]
  rw [integral_const_mul, h1, mul_assoc, hb σ hσ]
  push_cast
  rw [← Complex.conj_mul']
  ring

/-- The coefficients of a finite combination of normalized kernels at points of an interpolation
sequence are controlled by its norm. -/
private theorem exists_sum_norm_sq_le {Γ : Set (Cn n)} (hΓ : IsFockInterpolation Γ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (b : Cn n → ℂ) (T : Finset (Cn n)), ↑T ⊆ Γ →
      Integrable (fun z ↦ ‖∑ σ ∈ T, b σ * fockKernel σ z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) →
      ∑ σ ∈ T, ‖b σ‖ ^ 2 ≤
        D * ∫ z, ‖∑ σ ∈ T, b σ * fockKernel σ z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) := by
  classical
  obtain ⟨C, hC, hint⟩ := hΓ
  set c := C.toReal + 1 with hc
  have hc0 : 0 < c := by positivity
  have hπ : 0 < Real.pi ^ n := pow_pos Real.pi_pos n
  refine ⟨c ^ 1 / (Real.pi ^ n) ^ 2, by positivity, fun b T hT hFi ↦ ?_⟩
  set F : Cn n → ℂ := fun z ↦ ∑ σ ∈ T, b σ * fockKernel σ z with hF
  set S := ∑ σ ∈ T, ‖b σ‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set v : Cn n → ℂ := fun σ ↦ if σ ∈ T then b σ * (Real.exp (‖σ‖ ^ 2 / 2) : ℂ) else 0 with hv
  have hsum : fockSum Γ v = ENNReal.ofReal S := by
    rw [fockSum, tsum_subtype Γ fun σ ↦ ENNReal.ofReal (‖v σ‖ ^ 2 * Real.exp (-‖σ‖ ^ 2)),
      tsum_eq_sum (s := T), hS, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    · refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      rw [indicator_of_mem (hT hσ)]
      simp only [hv, ite_eq_left hσ, norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _), mul_pow]
      rw [mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add,
        show ((2 : ℕ) : ℝ) * (‖σ‖ ^ 2 / 2) + -‖σ‖ ^ 2 = 0 by push_cast; ring,
        Real.exp_zero, mul_one]
    · intro σ hσ
      simp [hv, hσ]
  obtain ⟨g, hg, hgv, hgn⟩ := hint v (by simp [hsum])
  have hg2 : fockSq g ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (hsum ▸ ENNReal.ofReal_ne_top)) hgn
  have hgc := hg.continuous
  have : Continuous F := by
    refine continuous_finsetSum _ fun σ _ ↦ continuous_const.mul ?_
    exact (((innerSL ℂ σ).continuous.sub continuous_const)).cexp
  have hgi : Integrable fun z ↦ ‖g z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) := by
    refine ⟨Continuous.aestronglyMeasurable (by fun_prop), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun z ↦ by positivity)]
    exact hg2.lt_top
  have hgS : ∫ z, ‖g z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) ≤ C.toReal * S := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hC (hsum ▸ ENNReal.ofReal_ne_top)) hgn
    rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_ofReal hS0] at h
    refine le_trans (le_of_eq ?_) h
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun z ↦ by positivity)
      hgi.aestronglyMeasurable]
    rfl
  have hb : ∀ σ ∈ T, g σ * Real.exp (-‖σ‖ ^ 2 / 2) = b σ := by
    intro σ hσ
    rw [hgv σ (hT hσ)]
    simp only [hv, ite_eq_left hσ]
    rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show ‖σ‖ ^ 2 / 2 + -‖σ‖ ^ 2 / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one, mul_one]
  have hpt : ∀ z, ‖g z * conj (F z) * Real.exp (-‖z‖ ^ 2)‖ ≤
      (Real.pi ^ n / c * (‖g z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) +
        c / Real.pi ^ n * (‖F z‖ ^ 2 * Real.exp (-‖z‖ ^ 2))) / 2 := by
    intro z
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg (Real.exp_nonneg _)]
    have h3 : ‖g z‖ * ‖F z‖ ≤
        (Real.pi ^ n / c * ‖g z‖ ^ 2 + c / Real.pi ^ n * ‖F z‖ ^ 2) / 2 := by
      have h4 := two_mul_le_add_sq (‖g z‖ * (Real.pi ^ n / c)) ‖F z‖
      have h5 : (Real.pi ^ n / c * ‖g z‖ ^ 2 + c / Real.pi ^ n * ‖F z‖ ^ 2) / 2 =
          ((‖g z‖ * (Real.pi ^ n / c)) ^ 2 + ‖F z‖ ^ 2) / (2 * (Real.pi ^ n / c)) := by
        field_simp
      rw [h5, le_div_iff₀ (by positivity)]
      linarith
    refine (mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)).trans_eq ?_
    ring
  have hle : Real.pi ^ n * S ≤
      (Real.pi ^ n / c * (C.toReal * S) +
        c / Real.pi ^ n * ∫ z, ‖F z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) / 2 := by
    have h1 := (hgi.const_mul (Real.pi ^ n / c)).fun_add (hFi.const_mul (c / Real.pi ^ n))
    have h2 := norm_integral_le_of_norm_le (h1.div_const 2) (.of_forall hpt)
    rw [hF, integral_mul_conj_sum_kernel hg hg2 b T hb, ← hS,
      Complex.norm_of_nonneg (by positivity), integral_div,
      integral_add (hgi.const_mul _) (hFi.const_mul _), integral_const_mul,
      integral_const_mul] at h2
    refine h2.trans ?_
    gcongr
  have h3 : Real.pi ^ n / c * (C.toReal * S) ≤ Real.pi ^ n * S := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc0, hc]
    nlinarith [mul_nonneg hπ.le hS0]
  have h4 : Real.pi ^ n * S ≤ c / Real.pi ^ n * ∫ z, ‖F z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) := by
    linarith
  rw [pow_one, sq, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hπ hπ)]
  rw [div_mul_eq_mul_div, le_div_iff₀ hπ] at h4
  linarith

/-- The Cauchy–Schwarz step of Schur's test. -/
private theorem sq_sum_norm_mul_exp_le {S : ℝ} {U : Finset (Cn n)} (a : Cn n → ℂ) (z : Cn n)
    (hsum : ∑ σ ∈ U, Real.exp (-(1 / 4) * ‖z - σ‖ ^ 2) ≤ S) :
    (∑ σ ∈ U, ‖z - σ‖ * ‖a σ‖ * Real.exp (-‖z - σ‖ ^ 2 / 2)) ^ 2 ≤
      4 * S * ∑ σ ∈ U, ‖a σ‖ ^ 2 * Real.exp (-‖z - σ‖ ^ 2 / 2) := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq U
    (fun σ ↦ ‖z - σ‖ * Real.exp (-‖z - σ‖ ^ 2 / 4))
    (fun σ ↦ ‖a σ‖ * Real.exp (-‖z - σ‖ ^ 2 / 4))
  have hsq : ∀ x : ℝ, Real.exp (-x ^ 2 / 4) ^ 2 = Real.exp (-x ^ 2 / 2) := fun x ↦ by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h3 : ∀ σ : Cn n, ‖z - σ‖ * Real.exp (-‖z - σ‖ ^ 2 / 4) *
      (‖a σ‖ * Real.exp (-‖z - σ‖ ^ 2 / 4)) =
      ‖z - σ‖ * ‖a σ‖ * Real.exp (-‖z - σ‖ ^ 2 / 2) := fun σ ↦ by
    rw [← hsq]
    ring
  simp only [h3, mul_pow, hsq] at h1
  have h4 : ∑ σ ∈ U, ‖z - σ‖ ^ 2 * Real.exp (-‖z - σ‖ ^ 2 / 2) ≤ 4 * S := by
    refine le_trans (Finset.sum_le_sum fun σ _ ↦ ?_)
      ((Finset.mul_sum U (fun σ ↦ Real.exp (-(1 / 4) * ‖z - σ‖ ^ 2)) 4).symm.le.trans
        (mul_le_mul_of_nonneg_left hsum zero_le_four))
    set x := ‖z - σ‖ ^ 2
    have h5 : x / 4 ≤ Real.exp (x / 4) := by linarith [Real.add_one_le_exp (x / 4)]
    have h6 : Real.exp (-x / 2) = Real.exp (-(1 / 4) * x) * Real.exp (-(x / 4)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h7 : x * Real.exp (-(x / 4)) ≤ 4 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith
    rw [h6, mul_left_comm, mul_comm 4]
    exact mul_le_mul_of_nonneg_left h7 (Real.exp_nonneg _)
  exact h1.trans (mul_le_mul_of_nonneg_right h4 (Finset.sum_nonneg fun _ _ ↦ by positivity))

/-- The far part of the series in Schur's test. -/
private theorem sum_far_le {δ S M R : ℝ} {Γ : Set (Cn n)} {a : Cn n → ℂ} (hs : IsSep δ Γ)
    (hM0 : 0 ≤ M)
    (hsum : ∀ Γ : Set (Cn n), IsSep δ Γ → ∀ T : Finset (Cn n), ↑T ⊆ Γ → ∀ z,
      ∑ σ ∈ T, Real.exp (-(1 / 4) * ‖z - σ‖ ^ 2) ≤ S)
    (ha : ∀ σ ∈ Γ, ‖a σ‖ ≤ M) (hR : 1 ≤ R) {ψ : Cn n → ℝ} (hψ01 : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1)
    (hψ0 : ∀ z, 2 * R ≤ ‖z‖ → ψ z = 0) (z : Cn n) (T' : Finset Γ) :
    ∑ σ ∈ T'.filter (fun σ : Γ ↦ ¬‖(σ : Cn n)‖ < 3 * R),
        |ψ σ - ψ z| * ‖a σ‖ * Real.exp (-‖z - σ‖ ^ 2 / 2) ≤
      (ball (0 : Cn n) (2 * R)).indicator (fun _ ↦ M * Real.exp (-R ^ 2 / 4) * S) z := by
  have hR0 : 0 < R := one_pos.trans_le hR
  set t : Γ → ℝ := fun σ ↦ |ψ σ - ψ z| * ‖a σ‖ * Real.exp (-‖z - σ‖ ^ 2 / 2)
  set T'' := T'.filter fun σ : Γ ↦ ¬‖(σ : Cn n)‖ < 3 * R
  have hfar : ∀ σ ∈ T'', 3 * R ≤ ‖(σ : Cn n)‖ ∧ ψ σ = 0 := fun σ hσ ↦ by
    have h1 := not_lt.1 (Finset.mem_filter.1 hσ).2
    exact ⟨h1, hψ0 _ (by linarith)⟩
  by_cases hz : z ∈ ball (0 : Cn n) (2 * R)
  · rw [indicator_of_mem hz]
    have hz' := mem_ball_zero_iff.1 hz
    have hM : ∀ σ ∈ T'', t σ ≤
        M * Real.exp (-R ^ 2 / 4) * Real.exp (-(1 / 4) * ‖z - σ‖ ^ 2) := by
      intro σ hσ
      have h1 := hfar σ hσ
      have h2 : R ≤ ‖z - σ‖ := by
        have := norm_le_norm_add_norm_sub z (σ : Cn n)
        linarith
      have h3 : |ψ σ - ψ z| ≤ 1 := by
        rw [h1.2, zero_sub, abs_neg, abs_of_nonneg (hψ01 z).1]
        exact (hψ01 z).2
      have h4 : Real.exp (-‖z - σ‖ ^ 2 / 2) ≤
          Real.exp (-R ^ 2 / 4) * Real.exp (-(1 / 4) * ‖z - σ‖ ^ 2) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have := pow_le_pow_left₀ hR0.le h2 2
        linarith
      have h5 : |ψ σ - ψ z| * ‖a σ‖ ≤ M :=
        (mul_le_of_le_one_left (norm_nonneg _) h3).trans (ha _ σ.property)
      rw [mul_assoc M]
      exact mul_le_mul h5 h4 (Real.exp_nonneg _)
        ((norm_nonneg _).trans (ha _ σ.property))
    refine (Finset.sum_le_sum hM).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM0 (Real.exp_nonneg _))
    have h := hsum Γ hs (T''.map (Function.Embedding.subtype _)) (fun x hx ↦ by
      obtain ⟨τ, -, rfl⟩ := Finset.mem_map.1 hx
      exact τ.property) z
    rwa [Finset.sum_map] at h
  · rw [indicator_of_notMem hz]
    refine (Finset.sum_eq_zero fun σ hσ ↦ ?_).le
    have h1 : ψ z = 0 := hψ0 z (not_lt.1 (mt mem_ball_zero_iff.2 hz))
    simp [h1, (hfar σ hσ).2]

/-- A vanishing series lets one replace the cut-off coefficients by differences. -/
private theorem sum_cutoff_eq_tsum {δ S M R : ℝ} {Γ : Set (Cn n)} {a : Cn n → ℂ} (hs : IsSep δ Γ)
    (hsum : ∀ Γ : Set (Cn n), IsSep δ Γ → ∀ T : Finset (Cn n), ↑T ⊆ Γ → ∀ z,
      ∑ σ ∈ T, Real.exp (-(1 / 4) * ‖z - σ‖ ^ 2) ≤ S)
    (ha : ∀ σ ∈ Γ, ‖a σ‖ ≤ M) (h0 : ∀ z, ∑' σ : Γ, a σ * fockKernel (σ : Cn n) z = 0)
    {ψ : Cn n → ℝ} (hψ01 : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1) (hψ0 : ∀ z, 2 * R ≤ ‖z‖ → ψ z = 0)
    {T : Finset (Cn n)} (hT : ↑T ⊆ Γ) (hTm : ∀ σ ∈ Γ, ‖σ‖ < 2 * R → σ ∈ T) (z : Cn n) :
    ∑ σ ∈ T, (ψ σ : ℂ) * a σ * fockKernel σ z =
      ∑' σ : Γ, ((ψ σ : ℂ) - ψ z) * (a σ * fockKernel (σ : Cn n) z) := by
  classical
  have h1 : Summable fun σ : Γ ↦ a σ * fockKernel (σ : Cn n) z := by
    have hb : ∀ σ : Γ, ‖a σ * fockKernel (σ : Cn n) z‖ ≤
        M * Real.exp (‖z‖ ^ 2 / 2) * Real.exp (-‖z - σ‖ ^ 2 / 2) := by
      intro σ
      have h2 : ‖fockKernel (σ : Cn n) z‖ =
          Real.exp (‖z‖ ^ 2 / 2) * Real.exp (-‖z - σ‖ ^ 2 / 2) := by
        rw [← norm_fockKernel_mul, mul_left_comm, ← Real.exp_add,
          show ‖z‖ ^ 2 / 2 + -‖z‖ ^ 2 / 2 = 0 by ring, Real.exp_zero, mul_one]
      rw [norm_mul, h2, mul_assoc]
      exact mul_le_mul_of_nonneg_right (ha _ σ.property) (by positivity)
    refine Summable.of_norm_bounded (Summable.mul_left _ ?_) hb
    refine summable_of_sum_le (c := S) (fun _ ↦ Real.exp_nonneg _) fun T' ↦ ?_
    have h := hsum Γ hs (T'.map (Function.Embedding.subtype _)) (fun x hx ↦ by
      obtain ⟨τ, -, rfl⟩ := Finset.mem_map.1 hx
      exact τ.property) z
    rw [Finset.sum_map] at h
    refine le_trans (Finset.sum_le_sum fun σ _ ↦ ?_) h
    rw [Function.Embedding.coe_subtype, Real.exp_le_exp]
    nlinarith [sq_nonneg ‖z - (σ : Cn n)‖]
  have h2 : ∑' σ : Γ, (ψ σ : ℂ) * (a σ * fockKernel (σ : Cn n) z) =
      ∑ σ ∈ T, (ψ σ : ℂ) * a σ * fockKernel (σ : Cn n) z := by
    rw [tsum_subtype Γ fun σ ↦ (ψ σ : ℂ) * (a σ * fockKernel (σ : Cn n) z), tsum_eq_sum (s := T)]
    · exact Finset.sum_congr rfl fun σ hσ ↦ by rw [indicator_of_mem (hT hσ), mul_assoc]
    · intro σ hσ
      by_cases h : σ ∈ Γ
      · rw [indicator_of_mem h, hψ0 σ (not_lt.1 fun h' ↦ hσ (hTm σ h h'))]
        simp
      · exact indicator_of_notMem h _
  have h3 : Summable fun σ : Γ ↦ (ψ σ : ℂ) * (a σ * fockKernel (σ : Cn n) z) := by
    refine Summable.of_norm_bounded h1.norm fun σ ↦ ?_
    rw [norm_mul, Complex.norm_of_nonneg (hψ01 _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hψ01 _).2
  simp only [sub_mul]
  rw [h3.tsum_sub (h1.mul_left _), tsum_mul_left, h0, mul_zero, sub_zero, h2]

/-- The pointwise estimate in Schur's test. -/
private theorem norm_sq_sum_cutoff_le {δ S M R K : ℝ} {Γ : Set (Cn n)} {a : Cn n → ℂ}
    (hs : IsSep δ Γ) (hM0 : 0 ≤ M)
    (hsum : ∀ Γ : Set (Cn n), IsSep δ Γ → ∀ T : Finset (Cn n), ↑T ⊆ Γ → ∀ z,
      ∑ σ ∈ T, Real.exp (-(1 / 4) * ‖z - σ‖ ^ 2) ≤ S)
    (ha : ∀ σ ∈ Γ, ‖a σ‖ ≤ M) (h0 : ∀ z, ∑' σ : Γ, a σ * fockKernel (σ : Cn n) z = 0) (hR : 1 ≤ R)
    {ψ : Cn n → ℝ} (hψ01 : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1) (hψ0 : ∀ z, 2 * R ≤ ‖z‖ → ψ z = 0)
    (hK : 0 ≤ K) (hψlip : ∀ z w, |ψ z - ψ w| ≤ K / R * ‖z - w‖) {T U : Finset (Cn n)}
    (hT : ↑T ⊆ Γ) (hTm : ∀ σ ∈ Γ, ‖σ‖ < 2 * R → σ ∈ T) (hU : ↑U ⊆ Γ)
    (hUm : ∀ σ ∈ Γ, ‖σ‖ < 3 * R → σ ∈ U) (z : Cn n) :
    ‖∑ σ ∈ T, (ψ σ : ℂ) * a σ * fockKernel (σ : Cn n) z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) ≤
      2 * ((K / R) ^ 2 * (4 * S) * ∑ σ ∈ U, ‖a σ‖ ^ 2 * Real.exp (-‖z - σ‖ ^ 2 / 2)) +
      2 * (ball (0 : Cn n) (2 * R)).indicator
        (fun _ ↦ (M * Real.exp (-R ^ 2 / 4) * S) ^ 2) z := by
  classical
  have hR0 : 0 < R := one_pos.trans_le hR
  set t : Γ → ℝ := fun σ ↦ |ψ σ - ψ z| * ‖a σ‖ * Real.exp (-‖z - σ‖ ^ 2 / 2) with ht
  set A1 := K / R * ∑ σ ∈ U, ‖z - σ‖ * ‖a σ‖ * Real.exp (-‖z - σ‖ ^ 2 / 2) with hA1
  set A2 := (ball (0 : Cn n) (2 * R)).indicator
    (fun _ ↦ M * Real.exp (-R ^ 2 / 4) * S) z with hA2
  have : 0 ≤ A1 := mul_nonneg (div_nonneg hK hR0.le)
    (Finset.sum_nonneg fun _ _ ↦ by positivity)
  -- the partial sums of the series of absolute values
  have hpart : ∀ T' : Finset Γ, ∑ σ ∈ T', t σ ≤ A1 + A2 := by
    intro T'
    rw [← Finset.sum_filter_add_sum_filter_not T' fun σ : Γ ↦ ‖(σ : Cn n)‖ < 3 * R]
    refine add_le_add ?_ ?_
    · rw [hA1, Finset.mul_sum]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
        (s := (T'.filter fun σ : Γ ↦ ‖(σ : Cn n)‖ < 3 * R).map (Function.Embedding.subtype _))
        (fun σ hσ ↦ ?_) fun σ _ _ ↦ mul_nonneg (div_nonneg hK hR0.le) (by positivity))
      · rw [Finset.sum_map]
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have h1 := hψlip σ z
        rw [norm_sub_rev] at h1
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
          (Real.exp_nonneg _)).trans_eq ?_
        simp only [Function.Embedding.coe_subtype]
        ring
      · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_map.1 hσ
        exact hUm _ τ.property (Finset.mem_filter.1 hτ).2
    · exact sum_far_le hs hM0 hsum ha hR hψ01 hψ0 z T'
  have ht0 : ∀ σ, 0 ≤ t σ := fun σ ↦ by positivity
  have htsum : Summable t := summable_of_sum_le ht0 hpart
  -- the identity
  have hnorm : ∀ σ : Γ, ‖((ψ σ : ℂ) - ψ z) * (a σ * fockKernel (σ : Cn n) z)‖ *
      Real.exp (-‖z‖ ^ 2 / 2) = t σ := by
    intro σ
    simp only [ht]
    rw [← norm_fockKernel_mul, norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    ring
  have hid := sum_cutoff_eq_tsum hs hsum ha h0 hψ01 hψ0 hT hTm z
  have hle : ‖∑ σ ∈ T, (ψ σ : ℂ) * a σ * fockKernel σ z‖ * Real.exp (-‖z‖ ^ 2 / 2) ≤ A1 + A2 := by
    have h1 : Summable fun σ : Γ ↦ ‖((ψ σ : ℂ) - ψ z) * (a σ * fockKernel (σ : Cn n) z)‖ := by
      refine (htsum.mul_right (Real.exp (-‖z‖ ^ 2 / 2))⁻¹).congr fun σ ↦ ?_
      rw [← hnorm, mul_inv_cancel_right₀ (Real.exp_pos _).ne']
    rw [hid]
    refine (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm h1) (Real.exp_nonneg _)).trans ?_
    rw [← tsum_mul_right]
    simp only [hnorm]
    exact htsum.tsum_le_of_sum_le hpart
  -- Cauchy–Schwarz
  have hA1sq : A1 ^ 2 ≤
      (K / R) ^ 2 * (4 * S) * ∑ σ ∈ U, ‖a σ‖ ^ 2 * Real.exp (-‖z - σ‖ ^ 2 / 2) := by
    rw [hA1, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sq_sum_norm_mul_exp_le a z (hsum Γ hs U hU z)) (sq_nonneg _)
  have hA2sq : A2 ^ 2 = (ball (0 : Cn n) (2 * R)).indicator
      (fun _ ↦ (M * Real.exp (-R ^ 2 / 4) * S) ^ 2) z := by
    simp only [hA2, indicator_apply]
    split_ifs <;> simp
  have h1 := pow_le_pow_left₀ (by positivity) hle 2
  have h2 : Real.exp (-‖z‖ ^ 2 / 2) ^ 2 = Real.exp (-‖z‖ ^ 2) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [mul_pow, h2] at h1
  rw [← hA2sq]
  nlinarith [sq_nonneg (A1 - A2)]

/-- The norm of the combination of kernels with the cut-off coefficients `ψ a` of a vanishing series
is small: Schur's test. -/
private theorem exists_integral_cutoff_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ P Q : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧ ∀ (Γ : Set (Cn n)) (a : Cn n → ℂ) (M : ℝ), IsSep δ Γ →
      0 ≤ M → (∀ σ ∈ Γ, ‖a σ‖ ≤ M) → (∀ z, ∑' σ : Γ, a σ * fockKernel (σ : Cn n) z = 0) →
      ∀ R : ℝ, 1 ≤ R → ∀ ψ : Cn n → ℝ, (∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1) →
        (∀ z, 2 * R ≤ ‖z‖ → ψ z = 0) → ∀ K : ℝ, 0 ≤ K → (∀ z w, |ψ z - ψ w| ≤ K / R * ‖z - w‖) →
        ∀ T U : Finset (Cn n), ↑T ⊆ Γ → (∀ σ ∈ Γ, ‖σ‖ < 2 * R → σ ∈ T) → ↑U ⊆ Γ →
          (∀ σ ∈ Γ, ‖σ‖ < 3 * R → σ ∈ U) →
          Integrable (fun z ↦ ‖∑ σ ∈ T, (ψ σ : ℂ) * a σ * fockKernel (σ : Cn n) z‖ ^ 2 *
            Real.exp (-‖z‖ ^ 2)) ∧
          ∫ z, ‖∑ σ ∈ T, (ψ σ : ℂ) * a σ * fockKernel (σ : Cn n) z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) ≤
            P * (K / R) ^ 2 * ∑ σ ∈ U, ‖a σ‖ ^ 2 +
              Q * M ^ 2 * R ^ (2 * n) * Real.exp (-R ^ 2 / 2) := by
  classical
  obtain ⟨S, hS, hsum⟩ := exists_sum_exp_le (n := n) hδ (c := 1 / 4) (by norm_num)
  set I := ∫ w : Cn n, Real.exp (-(1 / 2) * ‖w‖ ^ 2) with hI
  have : 0 ≤ I := integral_nonneg fun _ ↦ Real.exp_nonneg _
  set V := volume.real (ball (0 : Cn n) 1)
  have : 0 ≤ V := measureReal_nonneg
  refine ⟨8 * S * I, 2 * S ^ 2 * 2 ^ (2 * n) * V, by positivity, by positivity,
    fun Γ a M hs hM0 ha h0 R hR ψ hψ01 hψ0 K hK hψlip T U hT hTm hU hUm ↦ ?_⟩
  have : 0 < R := one_pos.trans_le hR
  set F : Cn n → ℂ := fun z ↦ ∑ σ ∈ T, (ψ σ : ℂ) * a σ * fockKernel (σ : Cn n) z
  set g : Cn n → Cn n → ℝ := fun σ z ↦ Real.exp (-‖z - σ‖ ^ 2 / 2) with hg
  set P1 : Cn n → ℝ := fun z ↦ (K / R) ^ 2 * (4 * S) * ∑ σ ∈ U, ‖a σ‖ ^ 2 * g σ z with hP1
  set P2 : Cn n → ℝ := (ball (0 : Cn n) (2 * R)).indicator
    fun _ ↦ (M * Real.exp (-R ^ 2 / 4) * S) ^ 2 with hP2
  have hgi : ∀ σ : Cn n, Integrable (g σ) := by
    intro σ
    refine ((integrable_exp_neg_mul_sq_norm (n := n) one_half_pos).comp_sub_right σ).congr
      (.of_forall fun z ↦ ?_)
    simp only [hg]
    congr 1
    ring
  have hgint : ∀ σ : Cn n, ∫ z, g σ z = I := by
    intro σ
    rw [hI, ← integral_sub_right_eq_self (fun w : Cn n ↦ Real.exp (-(1 / 2) * ‖w‖ ^ 2)) σ]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [hg]
    congr 1
    ring
  have hP1i : Integrable P1 :=
    (integrable_finsetSum _ fun σ _ ↦ (hgi σ).const_mul _).const_mul _
  have hP2i : Integrable P2 := (integrable_indicator_iff measurableSet_ball).2
    (integrableOn_const measure_ball_lt_top.ne)
  have hpt : ∀ z, ‖F z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) ≤ 2 * P1 z + 2 * P2 z := fun z ↦
    norm_sq_sum_cutoff_le hs hM0 hsum ha h0 hR hψ01 hψ0 hK hψlip hT hTm hU hUm z
  have hFc : Continuous F := by
    refine continuous_finsetSum _ fun σ _ ↦ continuous_const.mul ?_
    exact (((innerSL ℂ σ).continuous.sub continuous_const)).cexp
  have hsumi : Integrable fun z ↦ 2 * P1 z + 2 * P2 z := (hP1i.const_mul 2).add (hP2i.const_mul 2)
  have hFi : Integrable fun z ↦ ‖F z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) := by
    refine hsumi.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt z
  refine ⟨hFi, (integral_mono hFi hsumi hpt).trans_eq ?_⟩
  have h1 : ∫ z, P1 z = (K / R) ^ 2 * (4 * S) * ((∑ σ ∈ U, ‖a σ‖ ^ 2) * I) := by
    rw [hP1, integral_const_mul, integral_finsetSum _ fun σ _ ↦ (hgi σ).const_mul _,
      Finset.sum_mul]
    simp only [integral_const_mul, hgint]
  have h2 : ∫ z, P2 z = (2 * R) ^ (2 * n) * V * (M * Real.exp (-R ^ 2 / 4) * S) ^ 2 := by
    rw [hP2, integral_indicator_const _ measurableSet_ball,
      volume_real_ball_eq 0 (by positivity), smul_eq_mul]
  have h3 : Real.exp (-R ^ 2 / 4) ^ 2 = Real.exp (-R ^ 2 / 2) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [integral_add (hP1i.const_mul 2) (hP2i.const_mul 2), integral_const_mul (2 : ℝ) P1,
    integral_const_mul (2 : ℝ) P2, h1, h2, ← h3, mul_pow 2 R]
  ring

/-- The dual statement: the normalized kernels at the points of an interpolation sequence are
linearly independent for bounded coefficients. -/
theorem IsFockInterpolation.eq_zero {Γ : Set (Cn n)} (hΓ : IsFockInterpolation Γ) {a : Cn n → ℂ}
    {C : ℝ} (hC : ∀ σ ∈ Γ, ‖a σ‖ ≤ C)
    (h0 : ∀ z, ∑' σ : Γ, a σ * Complex.exp (inner ℂ (σ : Cn n) z) *
      Real.exp (-‖(σ : Cn n)‖ ^ 2 / 2) = 0) :
    ∀ σ ∈ Γ, a σ = 0 := by
  classical
  obtain ⟨δ, hδ, hs⟩ := hΓ.exists_isSep
  obtain ⟨D, hD, hdual⟩ := exists_sum_norm_sq_le hΓ
  obtain ⟨P, Q, hP, -, hschur⟩ := exists_integral_cutoff_le (n := n) hδ
  obtain ⟨K, hK, hcut⟩ := exists_cutoff (n := n)
  obtain ⟨B, -, hcard⟩ := exists_card_le (n := n) hδ
  set M := max C 0
  have ha : ∀ σ ∈ Γ, ‖a σ‖ ≤ M := fun σ hσ ↦ (hC σ hσ).trans (le_max_left _ _)
  have h0' : ∀ z, ∑' σ : Γ, a σ * fockKernel (σ : Cn n) z = 0 := by
    intro z
    refine (tsum_congr fun σ : Γ ↦ ?_).trans (h0 z)
    rw [fockKernel, sub_eq_add_neg, Complex.exp_add, mul_assoc, Complex.ofReal_exp, neg_div,
      Complex.ofReal_neg]
  have hfin : ∀ R : ℝ, (Γ ∩ ball (0 : Cn n) R).Finite := fun R ↦
    (hs.finite_inter_closedBall hδ R).subset (inter_subset_inter_right _ ball_subset_closedBall)
  set T : ℝ → Finset (Cn n) := fun R ↦ (hfin R).toFinset
  have hTsub : ∀ R, ↑(T R) ⊆ Γ := fun R σ hσ ↦ ((hfin R).mem_toFinset.1 hσ).1
  have hTmem : ∀ R, ∀ σ ∈ Γ, ‖σ‖ < R → σ ∈ T R := fun R σ hσ h ↦
    (hfin R).mem_toFinset.2 ⟨hσ, mem_ball_zero_iff.2 h⟩
  have hTmono : ∀ R R', R ≤ R' → T R ⊆ T R' := fun R R' h σ hσ ↦
    (hfin R').mem_toFinset.2 (inter_subset_inter_right _ (ball_subset_ball h)
      ((hfin R).mem_toFinset.1 hσ))
  set m : ℝ → ℝ := fun R ↦ ∑ σ ∈ T R, ‖a σ‖ ^ 2 with hm
  have hm0 : ∀ R, 0 ≤ m R := fun R ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set e : ℝ → ℝ := fun R ↦ D * (Q * M ^ 2) * (R ^ (2 * n) * Real.exp (-R ^ 2 / 2)) with he
  have hrec : ∀ R, 1 ≤ R → m R ≤ D * P * K ^ 2 / R ^ 2 * m (3 * R) + e R := by
    intro R hR
    have hR0 : 0 < R := one_pos.trans_le hR
    obtain ⟨ψ, -, hψ01, hψ1, hψ0, -, -, hψlip⟩ := hcut R hR0
    obtain ⟨hi, hle⟩ := hschur Γ a M hs (le_max_right _ _) ha h0' R hR ψ hψ01 hψ0 K hK
      hψlip (T (2 * R))
      (T (3 * R)) (hTsub _) (hTmem _) (hTsub _) (hTmem _)
    have h1 : m R ≤ ∑ σ ∈ T (2 * R), ‖(ψ σ : ℂ) * a σ‖ ^ 2 := by
      refine le_trans (Finset.sum_le_sum fun σ hσ ↦ ?_) (Finset.sum_le_sum_of_subset_of_nonneg
        (hTmono R (2 * R) (by linarith)) fun _ _ _ ↦ sq_nonneg _)
      have h2 := mem_ball_zero_iff.1 ((hfin R).mem_toFinset.1 hσ).2
      rw [hψ1 σ h2.le, Complex.ofReal_one, one_mul]
    refine h1.trans ((hdual _ _ (hTsub _) hi).trans ?_)
    refine (mul_le_mul_of_nonneg_left hle hD).trans_eq ?_
    simp only [he, hm, div_pow]
    ring
  have hgrow : ∀ R : ℝ, 1 ≤ R → m R ≤ M ^ 2 * B * R ^ (2 * n) := by
    intro R hR
    refine (Finset.sum_le_card_nsmul (T R) _ (M ^ 2) fun σ hσ ↦
      pow_le_pow_left₀ (norm_nonneg _) (ha σ (hTsub R hσ)) 2).trans ?_
    rw [nsmul_eq_mul, mul_assoc, mul_comm]
    refine mul_le_mul_of_nonneg_left (hcard Γ hs R hR (T R) (hTsub R) fun σ hσ ↦ ?_)
      (sq_nonneg _)
    exact (mem_ball_zero_iff.1 ((hfin R).mem_toFinset.1 hσ).2).le
  have hlim : Tendsto (fun R : ℝ ↦ R ^ (2 * n) * Real.exp (-R ^ 2 / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ R ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
    have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp h1).const_mul (2 ^ n)
    rw [mul_zero] at h2
    refine h2.congr fun R ↦ ?_
    simp only [Function.comp_apply]
    rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ two_ne_zero, ← pow_mul, neg_div]
  have hzero := eq_zero_of_iterate (m := m) (e := e) (A := D * P * K ^ 2) (by positivity) hm0
    (fun R R' h ↦ Finset.sum_le_sum_of_subset_of_nonneg (hTmono R R' h) fun _ _ _ ↦ sq_nonneg _)
    hgrow hrec (fun c hc ↦ by
      have h := (hlim.comp (tendsto_id.const_mul_atTop (one_pos.trans_le hc))).const_mul
        (D * (Q * M ^ 2))
      rwa [mul_zero] at h)
  intro σ hσ
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 (hzero (‖σ‖ + 1)) σ
    (hTmem _ σ hσ (lt_add_one _))
  simpa using h

/-- There are no sequences that are simultaneously sampling and interpolation for `BF²(ℂⁿ)`. -/
theorem not_isFockSampling_and_isFockInterpolation (hn : 1 ≤ n) (Γ : Set (Cn n)) :
    ¬(IsFockSampling Γ ∧ IsFockInterpolation Γ) := by
  classical
  rintro ⟨hS, hI⟩
  obtain ⟨δ, hδ, hs⟩ := hI.exists_isSep
  rcases Γ.eq_empty_or_nonempty with rfl | ⟨σ₀, hσ₀⟩
  · obtain ⟨C, -, h⟩ := hS
    have h1 : fockSq (fun _ : Cn n ↦ (1 : ℂ)) =
        ENNReal.ofReal (∫ z : Cn n, Real.exp (-‖z‖ ^ 2)) := by
      rw [ofReal_integral_eq_lintegral_ofReal _ (.of_forall fun _ ↦ Real.exp_nonneg _)]
      · simp [fockSq]
      · simpa only [neg_one_mul] using integrable_exp_neg_mul_sq_norm (n := n) one_pos
    have h2 := (h _ (differentiable_const 1) (h1 ▸ ENNReal.ofReal_ne_top)).1
    have h3 : fockSum (∅ : Set (Cn n)) (fun _ ↦ (1 : ℂ)) = 0 := by simp [fockSum]
    rw [h3, mul_zero, h1, integral_exp_neg_sq_norm, nonpos_iff_eq_zero,
      ENNReal.ofReal_eq_zero] at h2
    exact h2.not_gt (pow_pos Real.pi_pos n)
  · obtain ⟨C, hC, hint⟩ := hI
    set v : Cn n → ℂ := fun z ↦ if z = σ₀ then 1 else 0 with hv
    have hsum : fockSum Γ v ≠ ⊤ := by
      rw [fockSum, tsum_eq_single (⟨σ₀, hσ₀⟩ : Γ)]
      · exact ENNReal.ofReal_ne_top
      · intro b hb
        have : (b : Cn n) ≠ σ₀ := fun h ↦ hb (Subtype.ext h)
        simp [hv, this]
    obtain ⟨g, hg, hgv, hgn⟩ := hint v hsum
    obtain ⟨B, -, hgb⟩ := exists_norm_le_exp_of_fockSq hg
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hsum) hgn)
    set i₀ : Fin n := ⟨0, hn⟩
    set h : Cn n → ℂ := fun z ↦ (z i₀ - σ₀ i₀) * g z with hh
    have hhd : Differentiable ℂ h :=
      (((EuclideanSpace.proj (𝕜 := ℂ) i₀).differentiable).sub_const _).mul hg
    have hbound : ∀ z, ‖h z‖ ≤ (1 + ‖σ₀‖) * B * (1 + ‖z‖) ^ 1 * Real.exp (‖z‖ ^ 2 / 2) := by
      intro z
      have h1 : ‖z i₀ - σ₀ i₀‖ ≤ (1 + ‖σ₀‖) * (1 + ‖z‖) := by
        refine (PiLp.norm_apply_le (z - σ₀) i₀).trans ((norm_sub_le _ _).trans ?_)
        nlinarith [norm_nonneg z, norm_nonneg σ₀, mul_nonneg (norm_nonneg z) (norm_nonneg σ₀)]
      rw [hh]
      dsimp only
      rw [norm_mul, pow_one]
      refine (mul_le_mul h1 (hgb z) (norm_nonneg _) (by positivity)).trans_eq ?_
      ring
    have hzero := IsFockSampling.eq_zero hS hδ hs hhd hbound fun σ hσ ↦ by
      rcases eq_or_ne σ σ₀ with rfl | hne
      · simp [hh]
      · simp [hh, hgv σ hσ, hv, hne]
    have hg0 : g σ₀ = 0 := by
      set e : Cn n := EuclideanSpace.single i₀ 1 with he
      have h1 : Tendsto (fun t : ℂ ↦ g (σ₀ + t • e)) (𝓝[≠] 0) (𝓝 (g σ₀)) := by
        have : Continuous fun t : ℂ ↦ g (σ₀ + t • e) :=
          hg.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with t ht
      have h2 := congrFun hzero (σ₀ + t • e)
      simp only [hh, Pi.zero_apply, mul_eq_zero] at h2
      refine (h2.resolve_left ?_).symm
      simpa [he] using ht
    rw [hgv σ₀ hσ₀] at hg0
    simp [hv] at hg0

end FM
