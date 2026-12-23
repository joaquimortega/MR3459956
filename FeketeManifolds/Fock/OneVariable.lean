/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Fock.Basic
import AnalysisToolkit.Complex.JensenZeros
import FeketeManifolds.Fock.Planar
import FockHypersurfaces.Interpolation

/-!
# One variable: density conditions in the Bargmann–Fock space

The two consequences of the theorems of Seip and Wallstén that Section 9 needs. The critical density
is one point per area `π`: a ball of radius `r` contains `r²` points.

## Implementation notes

* The uniqueness theorem is Jensen's inequality (from the analysis toolkit). Its only input on `Γ`
  is the lower bound of the number of points in discs; no separation is used.
* The interpolating functions come from the quantitative interpolation theorem for hypersurfaces
  `FH.exists_extension` in dimension one, where the hypersurface is a finite set.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology ComplexConjugate

namespace FM

variable {n : ℕ}

/-! ## Density and uniqueness -/

/-- The zeros of an entire function that is not zero at the origin are finitely many in a disc. -/
private theorem finite_zeros_inter {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h0 : F 0 ≠ 0)
    {Z : Set ℂ} (hZ : ∀ t ∈ Z, F t = 0) (z : ℂ) (R : ℝ) : (Z ∩ closedBall z R).Finite := by
  by_contra h
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h
    (isCompact_closedBall z R) inter_subset_right
  rw [accPt_iff_frequently_nhdsNE] at hx
  have han : AnalyticOnNhd ℂ F univ := hF.differentiableOn.analyticOnNhd isOpen_univ
  exact h0 (han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ x)
    (hx.mono fun w hw ↦ hZ w hw.1) (mem_univ 0))

/-- A set with many points in the discs of radius `r` has many points in the large discs. -/
private theorem le_card_of_dense {Z : Set ℂ} {r c t : ℝ} (hr : 0 < r) (ht : r ≤ t)
    (hfin : ∀ z R, (Z ∩ closedBall z R).Finite)
    (hd : ∀ z, (1 + c) * r ^ 2 ≤ (Z ∩ closedBall z r).ncard) (T : Finset ℂ)
    (hT : ∀ u, u ∈ T ↔ u ∈ Z ∧ ‖u‖ ≤ t) : (1 + c) * (t - r) ^ 2 ≤ T.card := by
  classical
  set s := t - r
  have hs0 : 0 ≤ s := sub_nonneg.2 ht
  have hvol : ∀ (a : ℂ) (ρ : ℝ), 0 ≤ ρ → volume.real (closedBall a ρ) = Real.pi * ρ ^ 2 := by
    intro a ρ hρ
    rw [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hρ, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]
  set χ : ℂ → ℂ → ℝ := fun u ↦ (closedBall u r).indicator 1 with hχ
  have hχi : ∀ u, Integrable (χ u) := fun u ↦ (integrable_indicator_iff measurableSet_closedBall).2
    (integrableOn_const measure_closedBall_lt_top.ne)
  have hχ0 : ∀ u z, 0 ≤ χ u z := fun u z ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hpt : ∀ z ∈ closedBall (0 : ℂ) s, (1 + c) * r ^ 2 ≤ ∑ u ∈ T, χ u z := by
    intro z hz
    refine (hd z).trans ?_
    rw [ncard_eq_toFinset_card _ (hfin z r), Finset.cast_card]
    have hsub : (hfin z r).toFinset ⊆ T := by
      intro u hu
      rw [Finite.mem_toFinset] at hu
      refine (hT u).2 ⟨hu.1, ?_⟩
      have h1 := norm_le_norm_add_norm_sub' u z
      rw [← dist_eq_norm] at h1
      have h2 := mem_closedBall.1 hu.2
      have h3 := mem_closedBall_zero_iff.1 hz
      linarith
    refine le_trans (Finset.sum_le_sum fun u hu ↦ le_of_eq ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ hχ0 u z)
    rw [Finite.mem_toFinset] at hu
    have : z ∈ closedBall u r := by
      rw [mem_closedBall, dist_comm]
      exact hu.2
    simp [hχ, this]
  have hsum : Integrable fun z ↦ ∑ u ∈ T, χ u z := integrable_finsetSum _ fun u _ ↦ hχi u
  have h1 : ∫ _ in closedBall (0 : ℂ) s, (1 + c) * r ^ 2 ≤ ∫ z, ∑ u ∈ T, χ u z :=
    (setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne) hsum.integrableOn
      measurableSet_closedBall hpt).trans (setIntegral_le_integral hsum
      (.of_forall fun z ↦ Finset.sum_nonneg fun u _ ↦ hχ0 u z))
  have h2 : ∀ u, ∫ z, χ u z = Real.pi * r ^ 2 := fun u ↦ by
    rw [hχ]
    dsimp only
    rw [integral_indicator_one measurableSet_closedBall, hvol u r hr.le]
  rw [setIntegral_const, hvol 0 s hs0, smul_eq_mul, integral_finsetSum _ fun u _ ↦ hχi u] at h1
  simp only [h2, Finset.sum_const, nsmul_eq_mul] at h1
  have h3 : 0 < Real.pi * r ^ 2 := mul_pos Real.pi_pos (pow_pos hr 2)
  refine le_of_mul_le_mul_right ?_ h3
  linarith

/-- The integral of `n(t) / t` is at most the sum of `log (R / |u|)`. -/
private theorem integral_le_sum_log {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume r R) (T : Finset ℂ) (hT : ∀ u ∈ T, 0 < ‖u‖ ∧ ‖u‖ ≤ R)
    (hle : ∀ t ∈ Icc r R, g t ≤ ∑ u ∈ T, (Ici ‖u‖).indicator (fun x ↦ x⁻¹) t) :
    ∫ t in r..R, g t ≤ ∑ u ∈ T, Real.log (R / ‖u‖) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Icc r R) :=
    continuousOn_inv₀.mono fun x (hx : x ∈ Icc r R) ↦ (hr.trans_le hx.1).ne'
  have hinv : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Icc r R) := hcont.integrableOn_compact isCompact_Icc
  have hi : ∀ u : ℂ, IntegrableOn ((Ici ‖u‖).indicator fun x : ℝ ↦ x⁻¹) (Ioc r R) := fun u ↦
    (hinv.mono_set Ioc_subset_Icc_self).indicator measurableSet_Ici
  rw [intervalIntegral.integral_of_le hR]
  refine (setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).1 hg)
    (integrable_finsetSum _ fun u _ ↦ hi u) measurableSet_Ioc
    fun t ht ↦ hle t (Ioc_subset_Icc_self ht)).trans ?_
  rw [integral_finsetSum _ fun u _ ↦ hi u]
  refine Finset.sum_le_sum fun u hu ↦ ?_
  set m := max r ‖u‖
  have hm0 : 0 < m := hr.trans_le (le_max_left _ _)
  have hmR : m ≤ R := max_le hR (hT u hu).2
  have h1 : ∫ x in Ioc r R, (Ici ‖u‖).indicator (fun x : ℝ ↦ x⁻¹) x ≤
      ∫ x in Icc m R, x⁻¹ := by
    rw [setIntegral_indicator measurableSet_Ici]
    refine setIntegral_mono_set (hinv.mono_set (Icc_subset_Icc_left (le_max_left _ _)))
      ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun x hx ↦
        inv_nonneg.2 (hm0.le.trans hx.1))) (.of_forall fun x hx ↦ ?_)
    exact ⟨max_le hx.1.1.le hx.2, hx.1.2⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hmR,
    integral_inv_of_pos hm0 (hm0.trans_le hmR)] at h1
  refine h1.trans (Real.log_le_log (div_pos (hm0.trans_le hmR) hm0) ?_)
  exact div_le_div_of_nonneg_left (hr.le.trans hR) (hT u hu).1 (le_max_right _ _)

/-- Jensen's formula: an entire function of one variable with `|F| ≤ B e^{|t|²/2}` cannot vanish on
a set with more than `(1 + c) r²` points in the discs of radius `r`. -/
private theorem false_of_dense {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h0 : F 0 ≠ 0) {B : ℝ}
    (hB : ∀ t, ‖F t‖ ≤ B * Real.exp (‖t‖ ^ 2 / 2)) {Z : Set ℂ} (hZ : ∀ t ∈ Z, F t = 0)
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hd : ∀ z, (1 + c) * r ^ 2 ≤ (Z ∩ closedBall z r).ncard) : False := by
  classical
  have hfin := finite_zeros_inter hF h0 hZ
  set B' := max B 1
  have hB'1 : 1 ≤ B' := le_max_right _ _
  have han : AnalyticOnNhd ℂ F univ := hF.differentiableOn.analyticOnNhd isOpen_univ
  set K := Real.log B' - Real.log ‖F 0‖ with hK
  have hmain : ∀ R, r ≤ R → R * (c / 2 * R - 2 * (1 + c) * r) ≤ K := by
    intro R hR
    have hR0 : 0 < R := hr.trans_le hR
    set T := (hfin 0 R).toFinset with hT
    have hTmem : ∀ u ∈ T, u ∈ Z ∧ ‖u‖ ≤ R := fun u hu ↦ by
      rw [hT, Finite.mem_toFinset] at hu
      exact ⟨hu.1, mem_closedBall_zero_iff.1 hu.2⟩
    have hpos : ∀ u ∈ T, 0 < ‖u‖ := fun u hu ↦ by
      refine norm_pos_iff.2 fun h ↦ h0 ?_
      have h1 := hZ u (hTmem u hu).1
      rwa [h] at h1
    have hjensen := AnalysisToolkit.sum_log_div_norm_add_le_circleAverage (c := 0) hR0
      (han.mono (subset_univ _)) h0 T fun u hu ↦
        ⟨hZ u (hTmem u hu).1, by simpa using (hTmem u hu).2⟩
    simp only [sub_zero] at hjensen
    have hcirc : Real.circleAverage (fun z ↦ Real.log ‖F z‖) 0 R ≤ Real.log B' + R ^ 2 / 2 := by
      refine Real.circleAverage_mono_on_of_le_circle
        (MeromorphicOn.circleIntegrable_log_norm
          (han.mono (subset_univ _)).meromorphicOn) fun z hz ↦ ?_
      have hz' : ‖z‖ = R := by simpa [abs_of_pos hR0] using hz
      rcases eq_or_ne (F z) 0 with h | h
      · rw [h, norm_zero, Real.log_zero]
        exact add_nonneg (Real.log_nonneg hB'1) (by positivity)
      refine (Real.log_le_log (norm_pos_iff.2 h) ((hB z).trans
        (mul_le_mul_of_nonneg_right (le_max_left B 1) (Real.exp_nonneg _)))).trans_eq ?_
      rw [Real.log_mul (one_pos.trans_le hB'1).ne' (Real.exp_pos _).ne', Real.log_exp, hz']
    have hcount : ∫ t in r..R, (1 + c) * (t - 2 * r) ≤ ∑ u ∈ T, Real.log (R / ‖u‖) := by
      refine integral_le_sum_log hr hR (Continuous.intervalIntegrable (by fun_prop) _ _) T
        (fun u hu ↦ ⟨hpos u hu, (hTmem u hu).2⟩) fun t ht ↦ ?_
      have ht0 : 0 < t := hr.trans_le ht.1
      set Tt := T.filter fun u ↦ ‖u‖ ≤ t with hTt
      have hcard : (1 + c) * (t - r) ^ 2 ≤ Tt.card := by
        refine le_card_of_dense hr ht.1 hfin hd Tt fun u ↦ ?_
        rw [hTt, Finset.mem_filter, hT, Finite.mem_toFinset]
        refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, ?_⟩, h.2⟩⟩
        exact mem_closedBall_zero_iff.2 (h.2.trans ht.2)
      have hsum : ∑ u ∈ T, (Ici ‖u‖).indicator (fun x : ℝ ↦ x⁻¹) t = Tt.card * t⁻¹ := by
        simp only [indicator_apply, mem_Ici]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [hsum, ← div_eq_mul_inv, le_div_iff₀ ht0]
      refine le_trans ?_ hcard
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      nlinarith [sq_nonneg r]
    have hint : ∫ t in r..R, (1 + c) * (t - 2 * r) =
        (1 + c) * ((R ^ 2 - r ^ 2) / 2 - 2 * r * (R - r)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        intervalIntegral.intervalIntegrable_id intervalIntegrable_const, integral_id,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    have h1 : (1 + c) * (R ^ 2 / 2 - 2 * r * R) ≤
        (1 + c) * ((R ^ 2 - r ^ 2) / 2 - 2 * r * (R - r)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg r]) (by linarith)
    rw [hint] at hcount
    rw [hK]
    nlinarith
  have hlim : Tendsto (fun R : ℝ ↦ R * (c / 2 * R - 2 * (1 + c) * r)) atTop atTop := by
    refine tendsto_id.atTop_mul_atTop₀ ?_
    exact tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (half_pos hc))
  obtain ⟨R, h1, h2⟩ := ((hlim.eventually_gt_atTop K).and (eventually_ge_atTop r)).exists
  exact h1.not_ge (hmain R h2)

/-- The point of `ℂ¹` with coordinate `t`. -/
private noncomputable def pt (t : ℂ) : Cn 1 := WithLp.toLp 2 ![t]

/-- A point of `ℂ¹` is the point given by its coordinate. -/
private theorem pt_apply_zero (x : Cn 1) : pt (x 0) = x := by
  ext i
  rw [Subsingleton.elim i 0]
  rfl

/-- The norm of the point of `ℂ¹` with coordinate `t` is `‖t‖`. -/
private theorem norm_pt (t : ℂ) : ‖pt t‖ = ‖t‖ := by
  simp [pt, EuclideanSpace.norm_eq]

/-- The distance in `ℂ¹` is the distance of the coordinates. -/
private theorem dist_eq_dist_apply (x y : Cn 1) : dist x y = dist (x 0) (y 0) := by
  simp [EuclideanSpace.dist_eq, Real.sqrt_sq dist_nonneg]

/-- A set with more than `(1 + c) r²` points in the discs of a fixed radius `r` is a uniqueness set
for `BF^∞`. -/
theorem eq_zero_of_dense {Γ : Set (Cn 1)} {r c : ℝ} (hr : 0 < r)
    (hc : 0 < c) (hd : ∀ z, ENNReal.ofReal ((1 + c) * r ^ 2) ≤ (Γ ∩ closedBall z r).encard)
    {f : Cn 1 → ℂ} (hf : Differentiable ℂ f) {C : ℝ}
    (hC : ∀ z, ‖f z‖ ≤ C * Real.exp (‖z‖ ^ 2 / 2)) (h0 : ∀ σ ∈ Γ, f σ = 0) : f = 0 := by
  by_contra hne
  obtain ⟨z₀, hz₀⟩ : ∃ z, f z ≠ 0 := Function.ne_iff.1 hne
  set F : ℂ → ℂ := fun t ↦ fockShift z₀ f (pt t) with hF
  have hFd : Differentiable ℂ F := by
    refine (hf.fockShift z₀).comp fun t ↦ ?_
    have : pt = fun t ↦ t • pt 1 := by
      funext t
      ext i
      rw [Subsingleton.elim i 0]
      simp [pt]
    rw [this]
    exact differentiableAt_id.smul_const _
  have hF0 : F 0 ≠ 0 := by
    have h : pt 0 = 0 := by
      ext i
      rw [Subsingleton.elim i 0]
      simp [pt]
    simp only [hF, h, fockShift_zero]
    exact mul_ne_zero hz₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')
  have hbound : ∀ t, ‖F t‖ ≤ C * Real.exp (‖t‖ ^ 2 / 2) := by
    intro t
    have h1 := congrArg Real.sqrt (norm_fockShift_sq z₀ f (pt t))
    have h2 : ∀ a x : ℝ, 0 ≤ a → √(a ^ 2 * Real.exp (-x ^ 2)) = a * Real.exp (-x ^ 2 / 2) :=
      fun a x ha ↦ by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha, ← Real.exp_half]
    rw [h2 _ _ (norm_nonneg _), h2 _ _ (norm_nonneg _), norm_pt] at h1
    have h3 : ‖f (pt t + z₀)‖ * Real.exp (-‖pt t + z₀‖ ^ 2 / 2) ≤ C := by
      refine (mul_le_mul_of_nonneg_right (hC _) (Real.exp_nonneg _)).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, mul_one]
    rw [← h1, neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h3
    exact h3
  set Z : Set ℂ := {t : ℂ | pt t + z₀ ∈ Γ}
  have hZ : ∀ t ∈ Z, F t = 0 := fun t ht ↦ by
    simp only [hF, fockShift, h0 _ ht, zero_mul]
  refine false_of_dense hFd hF0 hbound hZ hr hc fun z ↦ ?_
  have himg : Γ ∩ closedBall (pt z + z₀) r = (fun t ↦ pt t + z₀) '' (Z ∩ closedBall z r) := by
    have hdist : ∀ t, dist (pt t + z₀) (pt z + z₀) = dist t z := fun t ↦ by
      rw [dist_add_right, dist_eq_dist_apply]
      rfl
    ext x
    constructor
    · rintro ⟨hx, hxr⟩
      have hx' : pt ((x - z₀) 0) + z₀ = x := by rw [pt_apply_zero, sub_add_cancel]
      refine ⟨(x - z₀) 0, ⟨?_, ?_⟩, hx'⟩
      · change _ ∈ Γ
        rwa [hx']
      · rw [mem_closedBall, ← hdist, hx']
        exact hxr
    · rintro ⟨t, ⟨ht, htr⟩, rfl⟩
      exact ⟨ht, by rwa [mem_closedBall, hdist]⟩
  have hinj : Function.Injective fun t : ℂ ↦ pt t + z₀ := fun a b h ↦
    congrArg (fun x : Cn 1 ↦ x 0) (add_right_cancel h)
  have h := hd (pt z + z₀)
  rw [himg, hinj.encard_image,
    ← (finite_zeros_inter hFd hF0 hZ z r).cast_ncard_eq, ENat.toENNReal_coe,
    ← ENNReal.ofReal_natCast] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).1 h

/-! ## Sparseness and interpolation -/

/-- The density condition of the interpolation theorem for the finite set of points. -/
private theorem leviMass_points_le {Γ : Set (Cn 1)} (hfin : Γ.Finite) {r c δ : ℝ} (hr : 0 < r)
    (hd : ∀ z, ((Γ ∩ ball z r).encard : ℝ≥0∞) ≤ ENNReal.ofReal ((1 - c) * r ^ 2))
    {Z : Finset ℂ} (hZmem : ∀ a, a ∈ Z ↔ ∃ x ∈ Γ, x 0 = a) (hZsep : FH.IsSeparated δ (Z : Set ℂ))
    {s : ℂ → ℂ} (hsd : Differentiable ℂ s) (hs0 : ∀ z, s z = 0 ↔ z ∈ (Z : Set ℂ))
    (hs1 : ∀ z ∈ (Z : Set ℂ), deriv s z ≠ 0) {φ : Cn 1 → ℝ} (hφ2 : ContDiff ℝ 2 φ)
    (hlevi : ∀ x v : Cn 1, FH.levi φ x v = ‖v‖ ^ 2 / 2) (z v : Cn 1) :
    FH.leviMass (fun x ↦ Real.log ‖s (x 0)‖) z r v ≤
      ENNReal.ofReal (1 - c) * FH.leviMass φ z r v := by
  classical
  have hball : volume (ball z r) = ENNReal.ofReal r ^ 2 * NNReal.pi := by
    have hpre : (fun ζ : ℂ ↦ pt ζ) ⁻¹' ball z r = ball (z 0) r := by
      ext ζ
      rw [mem_preimage, mem_ball, mem_ball, dist_eq_dist_apply]
      rfl
    have hpt : MeasurePreserving pt := FH.measurePreserving_cn_one
    rw [← hpt.measure_preimage measurableSet_ball.nullMeasurableSet, hpre, Complex.volume_ball]
  have hcount : FH.count (Z : Set ℂ) (z 0) r = (Γ ∩ ball z r).ncard := by
    have himg : (Z : Set ℂ) ∩ ball (z 0) r = (fun x : Cn 1 ↦ x 0) '' (Γ ∩ ball z r) := by
      ext a
      constructor
      · rintro ⟨ha, har⟩
        obtain ⟨x, hx, rfl⟩ := (hZmem a).1 ha
        exact ⟨x, ⟨hx, by rwa [mem_ball, dist_eq_dist_apply]⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxr⟩, rfl⟩
        exact ⟨(hZmem _).2 ⟨x, hx, rfl⟩, by rwa [mem_ball, ← dist_eq_dist_apply]⟩
    rw [FH.count, himg, ncard_image_of_injective]
    intro x y h
    rw [← pt_apply_zero x, ← pt_apply_zero y]
    exact congrArg (fun t : ℂ ↦ pt t) h
  have hcle : ENNReal.ofReal (FH.count (Z : Set ℂ) (z 0) r) ≤
      ENNReal.ofReal (1 - c) * ENNReal.ofReal (r ^ 2) := by
    rw [hcount, ← ENNReal.ofReal_mul' (sq_nonneg r), ENNReal.ofReal_natCast]
    have h := hd z
    rw [← (hfin.subset inter_subset_left).cast_ncard_eq, ENat.toENNReal_coe] at h
    exact h
  rw [FH.leviMass_log_line hZsep hsd hs0 hs1 z v r, FH.leviMass_eq_lintegral hφ2
    (fun x u ↦ by rw [hlevi]; positivity)]
  simp only [hlevi]
  rw [setLIntegral_const, hball, ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul_right hcle _).trans_eq ?_
  have h1 : ENNReal.ofReal (Real.pi / 2 * ‖v‖ ^ 2) =
      ENNReal.ofReal (‖v‖ ^ 2 / 2) * NNReal.pi := by
    rw [show Real.pi / 2 * ‖v‖ ^ 2 = ‖v‖ ^ 2 / 2 * Real.pi by ring,
      ENNReal.ofReal_mul (by positivity), ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  rw [h1, ENNReal.ofReal_pow hr.le]
  ring

/-- The norm of `BF²` as a norm of the interpolation theorem. -/
private theorem fockSq_eq_fockNorm_sq {F : Cn 1 → ℂ} (hF : Continuous F) {φ : Cn 1 → ℝ}
    (hφ : ∀ z, φ z = ‖z‖ ^ 2 / 2) : fockSq F = FH.fockNorm φ 2 F ^ 2 := by
  have hFm : AEStronglyMeasurable (fun z ↦ ‖F z‖ * Real.exp (-φ z)) volume := by
    have hφc : Continuous φ := by
      rw [funext hφ]
      fun_prop
    exact Continuous.aestronglyMeasurable (by fun_prop)
  rw [FH.fockNorm, ite_eq_right ENNReal.ofNat_ne_top,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hFm,
    ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num only
  rw [ENNReal.rpow_one, fockSq]
  refine lintegral_congr fun z ↦ ?_
  have h1 : ‖F z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) = (‖F z‖ * Real.exp (-φ z)) ^ 2 := by
    rw [mul_pow, ← Real.exp_natCast_mul]
    congr 2
    simp only [hφ]
    push_cast
    ring
  rw [h1, Real.eNorm_of_nonneg (by positivity), ENNReal.rpow_two,
    ENNReal.ofReal_pow (by positivity)]

/-- A separated set with less than `(1 - c) r²` points in the discs of a fixed radius `r` has
interpolating functions, with a constant that depends only on `δ`, `r`, `c`. -/
theorem exists_lagrange_of_sparse {δ r c : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ Γ : Set (Cn 1), Γ.Finite → IsSep δ Γ →
      (∀ z, ((Γ ∩ ball z r).encard : ℝ≥0∞) ≤ ENNReal.ofReal ((1 - c) * r ^ 2)) → ∀ σ ∈ Γ,
        ∃ f : Cn 1 → ℂ, Differentiable ℂ f ∧ f σ = Real.exp (‖σ‖ ^ 2 / 2) ∧
          (∀ τ ∈ Γ, τ ≠ σ → f τ = 0) ∧ fockSq f ≤ ENNReal.ofReal C := by
  classical
  obtain ⟨C, H⟩ := FH.exists_extension 1 (m := 1 / 2) (M := 1 / 2) (ε := δ / 2) (r := r) (c := c)
    (half_pos hδ) hr hc (p := 2) two_ne_zero
  refine ⟨(C : ℝ) ^ 2 + 1, by positivity, fun Γ hfin hsep hd σ hσ ↦ ?_⟩
  set Z : Finset ℂ := hfin.toFinset.image (fun x ↦ x 0) with hZ
  have hZmem : ∀ a, a ∈ Z ↔ ∃ x ∈ Γ, x 0 = a := fun a ↦ by simp [hZ]
  set s : ℂ → ℂ := fun t ↦ ∏ a ∈ Z, (t - a) with hs
  set T : Cn 1 → ℂ := fun x ↦ s (x 0)
  set φ : Cn 1 → ℝ := fun x ↦ ‖x‖ ^ 2 / 2 with hφ
  have hZsep : FH.IsSeparated δ (Z : Set ℂ) := by
    refine ⟨hδ, fun a ha b hb hab ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := (hZmem a).1 ha
    obtain ⟨y, hy, rfl⟩ := (hZmem b).1 hb
    rw [← dist_eq_dist_apply]
    exact hsep x hx y hy fun h ↦ hab (by rw [h])
  have hsd : Differentiable ℂ s :=
    Differentiable.fun_finsetProd fun a _ ↦ differentiable_id.sub_const a
  have hs0 : ∀ z, s z = 0 ↔ z ∈ (Z : Set ℂ) := fun z ↦ by
    simp [hs, Finset.prod_eq_zero_iff, sub_eq_zero]
  have hs1 : ∀ z ∈ (Z : Set ℂ), deriv s z ≠ 0 := by
    intro a ha
    have h1 : s = fun t ↦ (t - a) * ∏ b ∈ Z.erase a, (t - b) :=
      funext fun t ↦ (Finset.mul_prod_erase Z _ ha).symm
    have h2 : HasDerivAt s (∏ b ∈ Z.erase a, (a - b)) a := by
      have hP : Differentiable ℂ fun t : ℂ ↦ ∏ b ∈ Z.erase a, (t - b) :=
        Differentiable.fun_finsetProd fun b _ ↦ differentiable_id.sub_const b
      have := ((hasDerivAt_id a).sub_const a).mul (hP a).hasDerivAt
      rw [h1]
      refine this.congr_deriv ?_
      simp
    rw [h2.deriv]
    exact Finset.prod_ne_zero_iff.2 fun b hb ↦ sub_ne_zero.2 (Finset.ne_of_mem_erase hb).symm
  have hφ' : φ = fun x ↦ (1 / 2 : ℝ) * ‖x - 0‖ ^ 2 := by
    funext x
    simp only [hφ, sub_zero]
    ring
  have hφ2 : ContDiff ℝ 2 φ := by
    rw [hφ']
    exact contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  have hlevi : ∀ x v : Cn 1, FH.levi φ x v = ‖v‖ ^ 2 / 2 := by
    intro x v
    have h : ContDiffAt ℝ 2 (fun y : Cn 1 ↦ ‖y - 0‖ ^ 2) x :=
      ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt
    rw [hφ', FH.levi_const_mul _ h, FH.levi_norm_sub_sq]
    ring
  have hW : FH.IsWeight (1 / 2) (1 / 2) φ := by
    refine (FH.isWeight_iff_of_contDiff hφ2).2 ⟨by norm_num, fun z v ↦ ?_⟩
    rw [hlevi, one_div_mul_eq_div]
    exact ⟨le_rfl, le_rfl⟩
  have hmass : ∀ z v : Cn 1, FH.leviMass (fun x ↦ Real.log ‖T x‖) z r v ≤
      ENNReal.ofReal (1 - c) * FH.leviMass φ z r v := fun z v ↦
    leviMass_points_le hfin hr hd hZmem hZsep hsd hs0 hs1 hφ2 hlevi z v
  have hTdef : FH.IsDefining T := FH.isDefining_coord (n := 0) hsd hs0 hs1
  have hflat : FH.IsUniformlyFlat (δ / 2) T := FH.isUniformlyFlat_coord (n := 0) hZsep hsd hs0
  set f : Cn 1 → ℂ := fun x ↦ if x = σ then (Real.exp (‖σ‖ ^ 2 / 2) : ℂ) else 0 with hf
  have hmemW : ∀ x ∈ Γ, x ∈ FH.zeroSet T := fun x hx ↦
    (hs0 _).2 ((hZmem _).2 ⟨x, hx, rfl⟩)
  have hg : (fun x ↦ ‖f x‖ * Real.exp (-φ x)) = ({σ} : Set (Cn 1)).indicator fun _ ↦ (1 : ℝ) := by
    funext x
    by_cases h : x = σ
    · subst h
      rw [indicator_of_mem (mem_singleton x)]
      simp only [hf, hφ, ite_true]
      rw [Complex.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel,
        Real.exp_zero]
    · rw [indicator_of_notMem (mt mem_singleton_iff.1 h)]
      simp [hf, h]
  have harea : FH.area T {σ} = 1 := by
    have h0 : (2 * ((0 + 1 : ℕ) : ℝ) - 2) = 0 := by norm_num
    rw [FH.area, Measure.restrict_apply (measurableSet_singleton σ),
      inter_eq_left.2 (singleton_subset_iff.2 (hmemW σ hσ)), h0]
    exact Measure.hausdorffMeasure_zero_singleton σ
  have htrace : FH.traceNorm φ 2 T f = 1 := by
    rw [FH.traceNorm, ite_eq_right ENNReal.ofNat_ne_top, hg,
      eLpNorm_indicator_const (measurableSet_singleton σ).nullMeasurableSet two_ne_zero
        ENNReal.ofNat_ne_top, harea]
    simp
  obtain ⟨F, hF, hFf, hFn⟩ := H φ T hW hTdef hflat hmass f
    (FH.isHolomorphicOn_of_isSeparated hZsep hs0 f) (htrace ▸ ENNReal.one_lt_top)
  rw [htrace, mul_one] at hFn
  refine ⟨F, hF, ?_, fun τ hτ hne ↦ ?_, ?_⟩
  · rw [hFf σ (hmemW σ hσ)]
    exact ite_eq_left rfl
  · rw [hFf τ (hmemW τ hτ)]
    exact ite_eq_right hne
  have hsq : fockSq F = FH.fockNorm φ 2 F ^ 2 :=
    fockSq_eq_fockNorm_sq hF.continuous fun _ ↦ rfl
  rw [hsq]
  refine (pow_le_pow_left hFn 2).trans ?_
  rw [ENNReal.ofReal_add (sq_nonneg _) zero_le_one, ENNReal.ofReal_pow C.coe_nonneg,
    ENNReal.ofReal_coe_nnreal]
  exact le_self_add

end FM
