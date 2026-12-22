/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Levels
public import FeketeManifolds.Model.Limits

/-!
# Dimension one: the density conditions in scaled normal coordinates

For isotropic normal coordinates, `B(T w, r / √k)` is `T (B(w, r / a))` up to `o(1)`, and
`k ν(B(x, r / √k)) / (2π)` tends to `(r / a x)²`. So the conditions (47) and (52) say that the
sets `Σ_k` have more, or less, than `(r / a)²` points in the discs of radius `r / a`.
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ENNReal Topology

namespace FM

namespace LocalModel

section Geometry

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  {V : Measure X} {S : SectionSystem X} {n : ℕ} (𝓜 : LocalModel S V n univ)

/-- A radius is eventually smaller than the radius of the scaled charts. -/
theorem exists_lt_mul_sqrt (R : ℝ) : ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ k ≥ k₁, R < 𝓜.r₀ * √(k : ℝ) := by
  have h : Tendsto (fun k : ℕ ↦ 𝓜.r₀ * √(k : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop 𝓜.r₀_pos
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 (h.eventually_gt_atTop R)
  exact ⟨max k₁ 1, le_max_right _ _, fun k hk ↦ hk₁ k ((le_max_left _ _).trans hk)⟩

/-- The scaled chart sends `0` to the centre. -/
theorem T_zero' (x : X) (k : ℕ) : 𝓜.T x k 0 = x := by
  rw [T, smul_zero, 𝓜.T_zero x (mem_univ x)]

/-- The scaled charts are Lipschitz. -/
theorem sqrt_mul_dist_T_le (x : X) {k : ℕ} (hk : 1 ≤ k) {w w' : Cn n}
    (hw : ‖w‖ < 𝓜.r₀ * √(k : ℝ)) (hw' : ‖w'‖ < 𝓜.r₀ * √(k : ℝ)) :
    √(k : ℝ) * dist (𝓜.T x k w) (𝓜.T x k w') ≤ 𝓜.C * dist w w' := by
  have hs : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have h := 𝓜.dist_T_le (mem_univ x) hk hw hw'
  rwa [le_div_iff₀ hs, mul_comm] at h

/-- The inverses of the scaled charts are Lipschitz. -/
theorem dist_le_sqrt_mul_dist_T (x : X) {k : ℕ} (hk : 1 ≤ k) {w w' : Cn n}
    (hw : ‖w‖ < 𝓜.r₀ * √(k : ℝ)) (hw' : ‖w'‖ < 𝓜.r₀ * √(k : ℝ)) :
    dist w w' ≤ 𝓜.C * (√(k : ℝ) * dist (𝓜.T x k w) (𝓜.T x k w')) := by
  rw [← mul_assoc]
  exact 𝓜.le_dist_T (mem_univ x) hk hw hw'

/-- A point at distance `≤ ρ / √k` of the centre has coordinates of size `≤ C ρ`. -/
theorem exists_coord (x y : X) {k : ℕ} (hk : 1 ≤ k) {ρ : ℝ}
    (h : dist x y ≤ ρ / √(k : ℝ)) (hρ : 𝓜.C * ρ < 𝓜.r₀ * √(k : ℝ)) :
    ∃ w : Cn n, ‖w‖ ≤ 𝓜.C * ρ ∧ ‖w‖ < 𝓜.r₀ * √(k : ℝ) ∧ 𝓜.T x k w = y := by
  have hs : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hC : 0 < 𝓜.C := one_pos.trans_le 𝓜.one_le_C
  have h1 : dist x y < 𝓜.r₀ / 𝓜.C := by
    refine h.trans_lt ?_
    rw [div_lt_div_iff₀ hs hC, mul_comm]
    exact hρ
  obtain ⟨z, hz, hzy⟩ := 𝓜.surj x (mem_univ x) y h1
  have h2 := 𝓜.le_dist x (mem_univ x) z hz 0 (mem_ball_self 𝓜.r₀_pos)
  rw [hzy, 𝓜.T_zero x (mem_univ x), dist_zero_right, dist_comm y x] at h2
  have h3 : ‖√(k : ℝ) • z‖ ≤ 𝓜.C * ρ := by
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    refine (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h hC.le))
      hs.le).trans_eq ?_
    field_simp
  refine ⟨√(k : ℝ) • z, h3, h3.trans_lt hρ, ?_⟩
  rw [T, inv_smul_smul₀ hs.ne', hzy]

/-- The function `a` of isotropic coordinates is bounded above and below. -/
theorem le_isotropic {a : X → ℝ} (hiso : 𝓜.IsIsotropic a) (hn : n = 1) (x : X) :
    (√𝓜.C)⁻¹ ≤ a x ∧ a x ≤ √𝓜.C ∧ a x = √(𝓜.D x) := by
  obtain ⟨ha, hD⟩ := hiso.1 x (mem_univ x)
  subst hn
  have h := 𝓜.J_mem x (mem_univ x) 0 (mem_ball_self 𝓜.r₀_pos)
  have h2 : a x = √(𝓜.D x) := by rw [hD, mul_one, Real.sqrt_sq ha.le]
  refine ⟨?_, ?_, h2⟩
  · rw [h2, ← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt h.1
  · rw [h2]
    exact Real.sqrt_le_sqrt h.2.1

/-- In isotropic coordinates the balls `B(T z, r / √k)` are, up to `η`, the images of the balls
`B(z, r / a)`. -/
theorem exists_isotropic_balls {a : X → ℝ} (hiso : 𝓜.IsIsotropic a) (hn : n = 1) {r M η : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (hη : 0 < η) :
    ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ k ≥ k₁, ∀ y : X, ∀ z : Cn n, ‖z‖ ≤ M →
      ‖z‖ < 𝓜.r₀ * √(k : ℝ) ∧
      (∀ p, dist (𝓜.T y k z) p ≤ r / √(k : ℝ) → ∃ w : Cn n,
        ‖w‖ < 𝓜.r₀ * √(k : ℝ) ∧ 𝓜.T y k w = p ∧ ‖w - z‖ ≤ (r + η) / a y) ∧
      ∀ w : Cn n, ‖w - z‖ < (r - η) / a y →
        ‖w‖ < 𝓜.r₀ * √(k : ℝ) ∧ dist (𝓜.T y k w) (𝓜.T y k z) < r / √(k : ℝ) := by
  have hC : 0 < 𝓜.C := one_pos.trans_le 𝓜.one_le_C
  have hsC : 0 < √𝓜.C := Real.sqrt_pos.2 hC
  set K := 𝓜.C * (𝓜.C * M + r) + M + r * √𝓜.C
  have h1 : 0 ≤ 𝓜.C * (𝓜.C * M + r) := by positivity
  have h2 : 0 ≤ r * √𝓜.C := by positivity
  obtain ⟨k₂, hk₂, hiso2⟩ := hiso.2 K η hη
  obtain ⟨k₃, -, hk₃⟩ := 𝓜.exists_lt_mul_sqrt K
  refine ⟨max k₂ k₃, hk₂.trans (le_max_left _ _), fun k hk y z hz ↦ ?_⟩
  have hk2 : k₂ ≤ k := (le_max_left _ _).trans hk
  have hk1 : 1 ≤ k := hk₂.trans hk2
  have hk3 := hk₃ k ((le_max_right _ _).trans hk)
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk1)
  have hzK : ‖z‖ ≤ K := by linarith
  have hzr : ‖z‖ < 𝓜.r₀ * √(k : ℝ) := hzK.trans_lt hk3
  obtain ⟨ha1, -, -⟩ := 𝓜.le_isotropic hiso hn y
  have ha0 : 0 < a y := (hiso.1 y (mem_univ y)).1
  refine ⟨hzr, fun p hp ↦ ?_, fun w hw ↦ ?_⟩
  · have hyz : dist y (𝓜.T y k z) ≤ 𝓜.C * M / √(k : ℝ) := by
      have h := 𝓜.sqrt_mul_dist_T_le y hk1 (w := 0) (w' := z)
        (by rw [norm_zero]; exact mul_pos 𝓜.r₀_pos hsk) hzr
      rw [𝓜.T_zero', dist_zero_left] at h
      rw [le_div_iff₀ hsk, mul_comm]
      exact h.trans (mul_le_mul_of_nonneg_left hz hC.le)
    have hyp : dist y p ≤ (𝓜.C * M + r) / √(k : ℝ) := by
      rw [add_div]
      exact (dist_triangle _ (𝓜.T y k z) _).trans (add_le_add hyz hp)
    obtain ⟨w, hwC, hwr, rfl⟩ := 𝓜.exists_coord y p hk1 hyp
      ((show 𝓜.C * (𝓜.C * M + r) ≤ K by linarith).trans_lt hk3)
    refine ⟨w, hwr, rfl, ?_⟩
    have h := abs_le.1 (hiso2 k hk2 y (mem_univ y) w z (by linarith) hzK)
    have h3 : √(k : ℝ) * dist (𝓜.T y k w) (𝓜.T y k z) ≤ r := by
      rw [mul_comm, ← le_div_iff₀ hsk, dist_comm]
      exact hp
    rw [le_div_iff₀ ha0, mul_comm, ← dist_eq_norm]
    linarith [h.1]
  · have h3 : ‖w - z‖ < r * √𝓜.C := by
      refine hw.trans_le ?_
      rw [div_le_iff₀ ha0]
      have := mul_le_mul_of_nonneg_left ha1 (mul_nonneg hr.le hsC.le)
      rw [mul_assoc r, mul_inv_cancel₀ hsC.ne', mul_one] at this
      linarith
    have hwK : ‖w‖ ≤ K := by
      have := norm_le_norm_add_norm_sub' w z
      linarith
    refine ⟨hwK.trans_lt hk3, ?_⟩
    have h := abs_le.1 (hiso2 k hk2 y (mem_univ y) w z hwK hzK)
    rw [lt_div_iff₀ ha0, mul_comm, ← dist_eq_norm] at hw
    rw [lt_div_iff₀ hsk, mul_comm]
    linarith [h.2]

end Geometry

section Volume

/-- The area of a disc. -/
theorem volume_real_ball_one (z : Cn 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume.real (ball z ρ) = Real.pi * ρ ^ 2 := by
  have h : finrank ℝ (Cn 1) = 2 * 1 := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even h, h]
  simp [ENNReal.toReal_ofReal Real.pi_pos.le, hρ, mul_comm]

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
  {V : Measure X} {S : SectionSystem X} (𝓜 : LocalModel S V 1 univ)

omit [CompactSpace X] in
/-- The volume of the image of a disc by a scaled chart. -/
theorem abs_mul_volume_image_sub_le (x : X) {k : ℕ} (hk : 1 ≤ k) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρk : ρ < 𝓜.r₀ * √(k : ℝ)) :
    |(k : ℝ) * V.real (𝓜.T x k '' ball 0 ρ) - 𝓜.D x * (Real.pi * ρ ^ 2)| ≤
      𝓜.C * (ρ / √(k : ℝ)) * (Real.pi * ρ ^ 2) := by
  have hs : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hC : 0 < 𝓜.C := one_pos.trans_le 𝓜.one_le_C
  set B := ball (0 : Cn 1) (ρ / √(k : ℝ)) with hB
  have hρ' : ρ / √(k : ℝ) < 𝓜.r₀ := (div_lt_iff₀ hs).2 hρk
  have hBr : B ⊆ ball 0 𝓜.r₀ := ball_subset_ball hρ'.le
  have himage : 𝓜.T x k '' ball 0 ρ = 𝓜.T₀ x '' B := by
    have : (fun w : Cn 1 ↦ (√(k : ℝ))⁻¹ • w) '' ball 0 ρ = B := by
      rw [image_smul, _root_.smul_ball (inv_ne_zero hs.ne'), smul_zero, hB, norm_inv,
        Real.norm_of_nonneg hs.le, inv_mul_eq_div]
    rw [← this, image_image]
    rfl
  have hJ0 : ∀ z ∈ B, 0 ≤ 𝓜.J₀ x z := fun z hz ↦
    (inv_pos.2 hC).le.trans (𝓜.J_mem x (mem_univ x) z (hBr hz)).1
  have hJi : IntegrableOn (𝓜.J₀ x) B := by
    refine IntegrableOn.of_bound measure_ball_lt_top
      (((𝓜.continuousOn_J x (mem_univ x)).mono hBr).aestronglyMeasurable measurableSet_ball) 𝓜.C ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [Real.norm_of_nonneg (hJ0 z hz)]
    exact (𝓜.J_mem x (mem_univ x) z (hBr hz)).2.1
  have hV : V.real (𝓜.T₀ x '' B) = ∫ z in B, 𝓜.J₀ x z := by
    rw [measureReal_def, (𝓜.volume_image x (mem_univ x) B hBr measurableSet_ball).2,
      integral_eq_lintegral_of_nonneg_ae
        (by filter_upwards [ae_restrict_mem measurableSet_ball] with z hz using hJ0 z hz)
        hJi.aestronglyMeasurable]
  have hvol : volume.real B = Real.pi * ρ ^ 2 / k := by
    rw [hB, volume_real_ball_one _ (by positivity), div_pow, Real.sq_sqrt hk0.le, mul_div_assoc]
  have hbound : ‖∫ z in B, (𝓜.J₀ x z - 𝓜.D x)‖ ≤ 𝓜.C * (ρ / √(k : ℝ)) * volume.real B := by
    refine norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun z hz ↦ ?_
    refine (𝓜.J_mem x (mem_univ x) z (hBr hz)).2.2.trans
      (mul_le_mul_of_nonneg_left ?_ hC.le)
    exact (mem_ball_zero_iff.1 hz).le
  rw [integral_sub hJi (integrableOn_const measure_ball_lt_top.ne), setIntegral_const,
    smul_eq_mul, Real.norm_eq_abs] at hbound
  rw [himage, hV]
  have e : (k : ℝ) * (∫ z in B, 𝓜.J₀ x z) - 𝓜.D x * (Real.pi * ρ ^ 2) =
      k * ((∫ z in B, 𝓜.J₀ x z) - volume.real B * 𝓜.D x) := by
    rw [hvol]
    field_simp
  rw [e, abs_mul, abs_of_pos hk0]
  refine (mul_le_mul_of_nonneg_left hbound hk0.le).trans_eq ?_
  rw [hvol]
  field_simp

/-- The perturbation of `b²` that appears in `exists_abs_integral_sub_le` is small. -/
private lemma exists_perturbation {C B η s₀ : ℝ} (hC : 0 < C) (hη : 0 < η) (hs₀ : 0 < s₀) :
    ∃ s : ℝ, 0 < s ∧ s ≤ s₀ ∧ ∀ D ∈ Icc C⁻¹ C, ∀ b ∈ Icc (0 : ℝ) B, ∀ t : ℝ, |t| ≤ s →
      |(D + t) * (b + t) ^ 2 * (D⁻¹ + t) - b ^ 2| ≤ η := by
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p ∈ Icc C⁻¹ C ×ˢ Icc (0 : ℝ) B,
      |(p.1 + t) * (p.2 + t) ^ 2 * (p.1⁻¹ + t) - p.2 ^ 2| < η := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun p hp ↦ ?_
    have hp0 : p.1 ≠ 0 := ((inv_pos.2 hC).trans_le hp.1.1).ne'
    have hc : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦
        |(q.2.1 + q.1) * (q.2.2 + q.1) ^ 2 * (q.2.1⁻¹ + q.1) - q.2.2 ^ 2|) (0, p) := by
      fun_prop (disch := exact hp0)
    refine hc.eventually_lt_const ?_
    have : (p.1 + 0) * (p.2 + 0) ^ 2 * (p.1⁻¹ + 0) - p.2 ^ 2 = 0 := by
      rw [add_zero, add_zero, add_zero, mul_right_comm, mul_inv_cancel₀ hp0, one_mul, sub_self]
    simpa only [this, abs_zero] using hη
  obtain ⟨e, he, h'⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨min s₀ (e / 2), lt_min hs₀ (half_pos he), min_le_left _ _, fun D hD b hb t ht ↦ ?_⟩
  refine (h' (y := t) ?_ (D, b) ⟨hD, hb⟩).le
  rw [Real.dist_eq, sub_zero]
  exact (ht.trans (min_le_right _ _)).trans_lt (half_lt_self he)

variable {a : X → ℝ} [BorelSpace X] [IsFiniteMeasure V]

/-- The integral of `D⁻¹` on a small ball. -/
private lemma abs_setIntegral_inv_sub_le (hD : Continuous fun x ↦ (𝓜.D x)⁻¹) {s : ℝ}
    (hs : 0 < s) : ∃ τ : ℝ, 0 < τ ∧ ∀ x : X, ∀ ρ : ℝ, ρ ≤ τ →
      |(∫ y in ball x ρ, (𝓜.D y)⁻¹ ∂V) - V.real (ball x ρ) * (𝓜.D x)⁻¹| ≤
        s * V.real (ball x ρ) := by
  obtain ⟨τ, hτ, huc⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hD) s hs
  refine ⟨τ, hτ, fun x ρ hρ ↦ ?_⟩
  have h := norm_setIntegral_le_of_norm_le_const (μ := V)
    (f := fun y ↦ (𝓜.D y)⁻¹ - (𝓜.D x)⁻¹) (s := ball x ρ) (C := s)
    (measure_lt_top _ _) fun y hy ↦ by
      have := huc (a := y) (b := x) ((mem_ball.1 hy).trans_le hρ)
      rw [Real.dist_eq] at this
      rw [Real.norm_eq_abs]
      linarith
  rwa [integral_sub (hD.integrable_of_hasCompactSupport (.of_compactSpace _)).integrableOn
    (integrableOn_const (measure_ne_top _ _)), setIntegral_const, smul_eq_mul,
    Real.norm_eq_abs] at h

/-- The volume of a small ball in isotropic coordinates. -/
private lemma exists_volume_ball_bounds (hiso : 𝓜.IsIsotropic a) {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) (hsD : 2 * s ≤ 𝓜.C⁻¹) (hsr : 2 * s ≤ r / √𝓜.C) :
    ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ k ≥ k₁, ∀ x : X,
      (𝓜.D x - 2 * s) * (Real.pi * (r / a x - 2 * s) ^ 2) ≤
        (k : ℝ) * V.real (ball x (r / √(k : ℝ))) ∧
      (k : ℝ) * V.real (ball x (r / √(k : ℝ))) ≤
        (𝓜.D x + 2 * s) * (Real.pi * (r / a x + 2 * s) ^ 2) := by
  have hC : 0 < 𝓜.C := one_pos.trans_le 𝓜.one_le_C
  have hsC : 0 < √𝓜.C := Real.sqrt_pos.2 hC
  set B := r * √𝓜.C with hB
  have : 0 ≤ B := mul_nonneg hr.le hsC.le
  obtain ⟨k₂, hk₂, hbal⟩ := 𝓜.exists_isotropic_balls hiso rfl hr le_rfl
    (mul_pos hs (inv_pos.2 hsC))
  obtain ⟨k₃, -, hk₃⟩ := 𝓜.exists_lt_mul_sqrt (B + 2 * s)
  have h4 : Tendsto (fun k : ℕ ↦ √(k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨k₄, hk₄⟩ := eventually_atTop.1 (h4.eventually_ge_atTop (𝓜.C * (B + s) / s))
  refine ⟨max k₂ (max k₃ k₄), hk₂.trans (le_max_left _ _), fun k hk x ↦ ?_⟩
  have hk2 : k₂ ≤ k := (le_max_left _ _).trans hk
  have hk1 : 1 ≤ k := hk₂.trans hk2
  have hk3 := hk₃ k (((le_max_left _ _).trans (le_max_right _ _)).trans hk)
  have hkt := hk₄ k (((le_max_right _ _).trans (le_max_right _ _)).trans hk)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  obtain ⟨ha1, ha2, -⟩ := 𝓜.le_isotropic hiso rfl x
  have ha0 : 0 < a x := (hiso.1 x (mem_univ x)).1
  set b := r / a x with hbdef
  have hbB : b ≤ B := by
    rw [hbdef, hB, div_le_iff₀ ha0]
    have := mul_le_mul_of_nonneg_left ha1 (mul_nonneg hr.le hsC.le)
    rwa [mul_assoc r, mul_inv_cancel₀ hsC.ne', mul_one] at this
  have hbs : 2 * s ≤ b := hsr.trans (div_le_div_of_nonneg_left hr.le ha0 ha2)
  have hsa : s * (√𝓜.C)⁻¹ / a x ≤ s := by
    rw [div_le_iff₀ ha0]
    exact mul_le_mul_of_nonneg_left ha1 hs.le
  obtain ⟨-, hup, hdown⟩ := hbal k hk2 x 0 (by rw [norm_zero])
  rw [𝓜.T_zero'] at hup hdown
  have hsub1 : 𝓜.T x k '' ball 0 (b - s) ⊆ ball x (r / √(k : ℝ)) := by
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_ball_zero_iff] at hw
    refine (hdown w ?_).2
    rw [sub_zero, sub_div]
    linarith
  have hsub2 : ball x (r / √(k : ℝ)) ⊆ 𝓜.T x k '' ball 0 (b + 2 * s) := by
    intro y hy
    obtain ⟨w, -, hwy, hw⟩ := hup y (by rw [dist_comm]; exact (mem_ball.1 hy).le)
    refine ⟨w, ?_, hwy⟩
    rw [sub_zero, add_div] at hw
    rw [mem_ball_zero_iff]
    linarith
  have hsmall : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ B + 2 * s → 𝓜.C * (ρ / √(k : ℝ)) ≤ 2 * s := by
    intro ρ _ h1
    rw [← mul_div_assoc, div_le_iff₀ hsk]
    have h2 := (div_le_iff₀ hs).1 hkt
    have h3 := mul_le_mul_of_nonneg_left (show ρ ≤ 2 * (B + s) by linarith) hC.le
    linarith
  have hvol : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ B + 2 * s →
      (𝓜.D x - 2 * s) * (Real.pi * ρ ^ 2) ≤ (k : ℝ) * V.real (𝓜.T x k '' ball 0 ρ) ∧
      (k : ℝ) * V.real (𝓜.T x k '' ball 0 ρ) ≤ (𝓜.D x + 2 * s) * (Real.pi * ρ ^ 2) := by
    intro ρ hρ h1
    have h2 := abs_le.1 (𝓜.abs_mul_volume_image_sub_le x hk1 hρ (h1.trans_lt hk3))
    have h3 := mul_le_mul_of_nonneg_right (hsmall ρ hρ h1)
      (show 0 ≤ Real.pi * ρ ^ 2 by positivity)
    constructor <;> linarith [h2.1, h2.2]
  have hD2 : 2 * s ≤ 𝓜.D x :=
    hsD.trans (𝓜.J_mem x (mem_univ x) 0 (mem_ball_self 𝓜.r₀_pos)).1
  constructor
  · have hlow := (hvol (b - s) (by linarith) (by linarith)).1
    refine le_trans ?_ (hlow.trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub1) hk0.le))
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le) (by linarith)
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  · exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub2) hk0.le).trans
      (hvol (b + 2 * s) (by linarith) (by linarith)).2

/-- `k π⁻¹ ∫_{B(x, r / √k)} D⁻¹ dV` tends to `(r / a x)²`, uniformly in `x`. -/
theorem exists_abs_integral_sub_le (hiso : 𝓜.IsIsotropic a)
    (hD : Continuous fun x ↦ (𝓜.D x)⁻¹) {r : ℝ} (hr : 0 < r) {η : ℝ} (hη : 0 < η) :
    ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ k ≥ k₁, ∀ x, |(k : ℝ) / Real.pi *
      (∫ y in ball x (r / √(k : ℝ)), (𝓜.D y)⁻¹ ∂V) - (r / a x) ^ 2| ≤ η := by
  have hC : 0 < 𝓜.C := one_pos.trans_le 𝓜.one_le_C
  have hsC : 0 < √𝓜.C := Real.sqrt_pos.2 hC
  obtain ⟨s', hs', hss', hper⟩ := exists_perturbation (B := r * √𝓜.C)
    (s₀ := min 𝓜.C⁻¹ (r / √𝓜.C)) hC hη (lt_min (inv_pos.2 hC) (div_pos hr hsC))
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ s' = 2 * s := ⟨s' / 2, half_pos hs', by ring⟩
  obtain ⟨k₂, hk₂, hvol⟩ := 𝓜.exists_volume_ball_bounds hiso hr hs
    (hss'.trans (min_le_left _ _)) (hss'.trans (min_le_right _ _))
  obtain ⟨τ, hτ, hint⟩ := 𝓜.abs_setIntegral_inv_sub_le (V := V) hD hs
  have h4 : Tendsto (fun k : ℕ ↦ √(k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨k₃, hk₃⟩ := eventually_atTop.1 (h4.eventually_ge_atTop (r / τ))
  refine ⟨max k₂ k₃, hk₂.trans (le_max_left _ _), fun k hk x ↦ ?_⟩
  have hk2 : k₂ ≤ k := (le_max_left _ _).trans hk
  have hkτ := hk₃ k ((le_max_right _ _).trans hk)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk₂.trans hk2
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  obtain ⟨ha1, ha2, -⟩ := 𝓜.le_isotropic hiso rfl x
  have ha0 : 0 < a x := (hiso.1 x (mem_univ x)).1
  obtain ⟨hWlow, hWupp⟩ := hvol k hk2 x
  set b := r / a x with hbdef
  have hbB : b ≤ r * √𝓜.C := by
    rw [hbdef, div_le_iff₀ ha0]
    have := mul_le_mul_of_nonneg_left ha1 (mul_nonneg hr.le hsC.le)
    rwa [mul_assoc r, mul_inv_cancel₀ hsC.ne', mul_one] at this
  have hbs : 2 * s ≤ b :=
    hss'.trans ((min_le_right _ _).trans (div_le_div_of_nonneg_left hr.le ha0 ha2))
  have hrτ : r / √(k : ℝ) ≤ τ := by
    rw [div_le_iff₀ hsk, mul_comm]
    exact (div_le_iff₀ hτ).1 hkτ
  have hint := hint x _ hrτ
  set I := ∫ y in ball x (r / √(k : ℝ)), (𝓜.D y)⁻¹ ∂V
  set W := (k : ℝ) * V.real (ball x (r / √(k : ℝ))) with hW
  have hW0 : 0 ≤ W := mul_nonneg hk0.le measureReal_nonneg
  have hD1 := (𝓜.J_mem x (mem_univ x) 0 (mem_ball_self 𝓜.r₀_pos)).1
  have hDC : 𝓜.D x ≤ 𝓜.C := (𝓜.J_mem x (mem_univ x) 0 (mem_ball_self 𝓜.r₀_pos)).2.1
  have hD0 : 0 < 𝓜.D x := (inv_pos.2 hC).trans_le hD1
  have hD2 : 2 * s ≤ 𝓜.D x := (hss'.trans (min_le_left _ _)).trans hD1
  have hDi : 2 * s ≤ (𝓜.D x)⁻¹ := (hss'.trans (min_le_left _ _)).trans (inv_anti₀ hD0 hDC)
  have hIW : |(k : ℝ) / Real.pi * I - W / Real.pi * (𝓜.D x)⁻¹| ≤ W / Real.pi * s := by
    have e1 : (k : ℝ) / Real.pi * I - W / Real.pi * (𝓜.D x)⁻¹ =
        k / Real.pi * (I - V.real (ball x (r / √(k : ℝ))) * (𝓜.D x)⁻¹) := by
      rw [hW]
      ring
    rw [e1, abs_mul, abs_of_nonneg (div_nonneg hk0.le Real.pi_pos.le)]
    refine (mul_le_mul_of_nonneg_left hint (div_nonneg hk0.le Real.pi_pos.le)).trans_eq ?_
    rw [hW]
    ring
  have hIW' := abs_le.1 hIW
  have hDmem : 𝓜.D x ∈ Icc 𝓜.C⁻¹ 𝓜.C := ⟨hD1, hDC⟩
  have hb0 : 0 ≤ b := hs'.le.trans hbs
  have hp := abs_le.1 (hper _ hDmem b ⟨hb0, hbB⟩ (2 * s) (abs_of_pos hs').le)
  have hm := abs_le.1 (hper _ hDmem b ⟨hb0, hbB⟩ (-(2 * s))
    (by rw [abs_neg, abs_of_pos hs']))
  simp only [← sub_eq_add_neg] at hm
  have hup : (k : ℝ) / Real.pi * I ≤
      (𝓜.D x + 2 * s) * (b + 2 * s) ^ 2 * ((𝓜.D x)⁻¹ + 2 * s) := by
    have h1 : W / Real.pi ≤ (𝓜.D x + 2 * s) * (b + 2 * s) ^ 2 := by
      rw [div_le_iff₀ Real.pi_pos]
      exact hWupp.trans_eq (by ring)
    have h2 := mul_le_mul h1 (show (𝓜.D x)⁻¹ + s ≤ (𝓜.D x)⁻¹ + 2 * s by linarith)
      (add_nonneg (inv_nonneg.2 hD0.le) hs.le)
      (mul_nonneg (by linarith) (sq_nonneg _))
    linarith [hIW'.2]
  have hdown : (𝓜.D x - 2 * s) * (b - 2 * s) ^ 2 * ((𝓜.D x)⁻¹ - 2 * s) ≤
      (k : ℝ) / Real.pi * I := by
    have h1 : (𝓜.D x - 2 * s) * (b - 2 * s) ^ 2 ≤ W / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]
      exact le_of_eq_of_le (by ring) hWlow
    have h2 := mul_le_mul h1 (show (𝓜.D x)⁻¹ - 2 * s ≤ (𝓜.D x)⁻¹ - s by linarith)
      (by linarith) (div_nonneg hW0 Real.pi_pos.le)
    linarith [hIW'.1]
  rw [abs_le]
  constructor <;> linarith [hp.1, hp.2, hm.1, hm.2]

end Volume

section Density

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] {S : SectionSystem X} (𝓜 : LocalModel S V 1 univ)
  {β a : X → ℝ} {ν : Measure X}

/-- The measure `ν` of a small ball, in terms of `(r / a)²`. -/
theorem exists_abs_nu_sub_le (hP : S.IsPositive V 1 β) (hiso : 𝓜.IsIsotropic a)
    (hβ : ∀ x, β x = 1 / (Real.pi ^ 1 * 𝓜.D x))
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity 1))
    {r : ℝ} (hr : 0 < r) {η : ℝ} (hη : 0 < η) :
    ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ k ≥ k₁, ∀ x,
      |criticalDensity 1 * (k * ν.real (ball x (r / √(k : ℝ)))) - (r / a x) ^ 2| ≤ η := by
  have hcrit : 0 < criticalDensity 1 := by
    unfold criticalDensity
    positivity
  have hDi : (fun x ↦ (𝓜.D x)⁻¹) = fun x ↦ Real.pi * β x := by
    funext x
    rw [hβ, pow_one, one_div, mul_inv, mul_inv_cancel_left₀ Real.pi_ne_zero]
  have hD : Continuous fun x ↦ (𝓜.D x)⁻¹ := hDi ▸ continuous_const.mul hP.continuous
  obtain ⟨k₁, hk₁, h⟩ := 𝓜.exists_abs_integral_sub_le (V := V) hiso hD hr hη
  refine ⟨k₁, hk₁, fun k hk x ↦ ?_⟩
  have hβc : Continuous fun x ↦ β x / criticalDensity 1 := hP.continuous.div_const _
  have hνr : criticalDensity 1 * ν.real (ball x (r / √(k : ℝ))) =
      (∫ y in ball x (r / √(k : ℝ)), (𝓜.D y)⁻¹ ∂V) / Real.pi := by
    have h0 : ∀ y, 0 ≤ β y / criticalDensity 1 := fun y ↦ (div_pos (hP.pos y) hcrit).le
    rw [measureReal_def, hν, withDensity_apply _ measurableSet_ball,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hβc.aestronglyMeasurable,
      integral_div, mul_div_cancel₀ _ hcrit.ne', hDi, integral_const_mul,
      mul_div_cancel_left₀ _ Real.pi_ne_zero]
  have e : criticalDensity 1 * (k * ν.real (ball x (r / √(k : ℝ)))) =
      k / Real.pi * ∫ y in ball x (r / √(k : ℝ)), (𝓜.D y)⁻¹ ∂V := by
    rw [mul_left_comm, hνr]
    ring
  rw [e]
  exact h k hk x

omit [BorelSpace X] [IsFiniteMeasure V] in
/-- The functions `(r / a)²` are uniformly continuous. -/
private lemma exists_abs_sq_div_sub_le (hP : S.IsPositive V 1 β) (hiso : 𝓜.IsIsotropic a)
    (hβ : ∀ x, β x = 1 / (Real.pi ^ 1 * 𝓜.D x)) (r : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ x y, dist x y < τ → |(r / a x) ^ 2 - (r / a y) ^ 2| ≤ η := by
  have e : (fun x ↦ (r / a x) ^ 2) = fun x ↦ r ^ 2 * (Real.pi * β x) := by
    funext x
    obtain ⟨-, hD⟩ := hiso.1 x (mem_univ x)
    rw [mul_one] at hD
    rw [hβ, pow_one, one_div, mul_inv, mul_inv_cancel_left₀ Real.pi_ne_zero, hD, div_pow,
      div_eq_mul_inv]
  have hc : Continuous fun x ↦ (r / a x) ^ 2 :=
    e ▸ continuous_const.mul (continuous_const.mul hP.continuous)
  obtain ⟨τ, hτ, h⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hc) η hη
  refine ⟨τ, hτ, fun x y hxy ↦ ?_⟩
  have := h hxy
  rw [Real.dist_eq] at this
  exact this.le

/-- Condition (47) in coordinates. -/
theorem exists_dense_coord (hP : S.IsPositive V 1 β) (hiso : 𝓜.IsIsotropic a)
    (hβ : ∀ x, β x = 1 / (Real.pi ^ 1 * 𝓜.D x))
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity 1)) {Λ : ℕ → Finset X}
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {k₀ : ℕ}
    (h : ∀ k ≥ k₀, ∀ x, criticalDensity 1 + ε <
      ((Λ k : Set X) ∩ ball x (r / √k)).ncard / (k * ν.real (ball x (r / √k)))) :
    ∃ c : ℝ, 0 < c ∧ ∀ M η : ℝ, 0 ≤ M → 0 < η → ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ k ≥ k₁, ∀ y : X,
      ∀ z : Cn 1, ‖z‖ ≤ M → (1 + c) * (r / a y) ^ 2 ≤
        ((𝓜.pull y k (Λ k) ∩ closedBall z (r / a y + η)).ncard : ℝ) := by
  have hcrit : 0 < criticalDensity 1 := by
    unfold criticalDensity
    positivity
  have hC : 0 < 𝓜.C := one_pos.trans_le 𝓜.one_le_C
  have hsC : 0 < √𝓜.C := Real.sqrt_pos.2 hC
  set crit := criticalDensity 1
  set c := ε / (2 * crit) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c, hc0, fun M η hM hη ↦ ?_⟩
  set gmin := (r / √𝓜.C) ^ 2
  have hgmin0 : 0 < gmin := by positivity
  set e := c * gmin / (2 * (1 + 2 * c)) with he
  have he0 : 0 < e := by positivity
  obtain ⟨k₂, hk₂, hν2⟩ := 𝓜.exists_abs_nu_sub_le hP hiso hβ hν hr he0
  obtain ⟨τ, hτ, hτg⟩ := 𝓜.exists_abs_sq_div_sub_le hP hiso hβ r he0
  obtain ⟨k₃, hk₃, hbal⟩ := 𝓜.exists_isotropic_balls hiso rfl hr hM
    (mul_pos hη (inv_pos.2 hsC))
  have h4 : Tendsto (fun k : ℕ ↦ √(k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨k₄, hk₄⟩ := eventually_atTop.1 (h4.eventually_gt_atTop (𝓜.C * M / τ))
  refine ⟨max k₀ (max k₂ (max k₃ k₄)), hk₂.trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun k hk y z hz ↦ ?_⟩
  simp only [ge_iff_le, max_le_iff] at hk
  obtain ⟨hk0', hk2, hk3, hk4⟩ := hk
  have hk1 : 1 ≤ k := hk₃.trans hk3
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk1)
  obtain ⟨hzr, hup, -⟩ := hbal k hk3 y z hz
  set x := 𝓜.T y k z
  obtain ⟨ha1, ha2, -⟩ := 𝓜.le_isotropic hiso rfl y
  have ha0 : 0 < a y := (hiso.1 y (mem_univ y)).1
  have hxy : dist x y < τ := by
    have h1 := 𝓜.sqrt_mul_dist_T_le y hk1 (w := z) (w' := 0) hzr
      (by rw [norm_zero]; exact mul_pos 𝓜.r₀_pos hsk)
    rw [𝓜.T_zero', dist_zero_right] at h1
    have h2 := (div_lt_iff₀ hτ).1 (hk₄ k hk4)
    have h3 := mul_le_mul_of_nonneg_left hz hC.le
    exact lt_of_mul_lt_mul_left (show √(k : ℝ) * dist x y < √k * τ by linarith) hsk.le
  -- the points of `Λ k` in the ball are images of points of `Σ`
  have hsub : (Λ k : Set X) ∩ ball x (r / √k) ⊆
      𝓜.T y k '' (𝓜.pull y k (Λ k) ∩ closedBall z (r / a y + η)) := by
    rintro p ⟨hpΛ, hp⟩
    obtain ⟨w, hwr, rfl, hw⟩ := hup p (by rw [dist_comm]; exact (mem_ball.1 hp).le)
    refine ⟨w, ⟨⟨mem_ball_zero_iff.2 hwr, hpΛ⟩, ?_⟩, rfl⟩
    rw [mem_closedBall, dist_eq_norm]
    refine hw.trans ?_
    rw [add_div]
    refine add_le_add le_rfl ((div_le_iff₀ ha0).2 ?_)
    exact mul_le_mul_of_nonneg_left ha1 hη.le
  have hfin : (𝓜.pull y k (Λ k) ∩ closedBall z (r / a y + η)).Finite :=
    (𝓜.finite_pull (mem_univ y) k _).inter_of_left _
  have hcard : ((Λ k : Set X) ∩ ball x (r / √k)).ncard ≤
      (𝓜.pull y k (Λ k) ∩ closedBall z (r / a y + η)).ncard :=
    (ncard_le_ncard hsub (hfin.image _)).trans (ncard_image_le hfin)
  refine le_trans ?_ (Nat.cast_le.2 hcard)
  -- the count
  have hd := h k hk0' x
  set N : ℝ := ((((Λ k : Set X) ∩ ball x (r / √k)).ncard : ℕ) : ℝ)
  set m := (k : ℝ) * ν.real (ball x (r / √k)) with hm
  have hm0 : 0 < m := by
    refine lt_of_le_of_ne (mul_nonneg (Nat.cast_nonneg k) measureReal_nonneg) fun h0 ↦ ?_
    rw [← h0, div_zero] at hd
    linarith
  rw [lt_div_iff₀ hm0] at hd
  have h1 := abs_le.1 (hν2 k hk2 x)
  have h2 := abs_le.1 (hτg x y hxy)
  have hg : gmin ≤ (r / a y) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hr.le ha0 ha2) 2
  have h3 : (crit + ε) * m = (1 + 2 * c) * (crit * m) := by
    rw [hc]
    field_simp
  have h4 : (r / a y) ^ 2 - 2 * e ≤ crit * m := by linarith [h1.1, h2.1]
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 + 2 * c by positivity)
  have h6 : (1 + 2 * c) * (2 * e) = c * gmin := by
    rw [he]
    field_simp
  have h7 := mul_le_mul_of_nonneg_left hg hc0.le
  linarith

/-- Condition (52) in coordinates. -/
theorem exists_sparse_coord (hP : S.IsPositive V 1 β) (hiso : 𝓜.IsIsotropic a)
    (hβ : ∀ x, β x = 1 / (Real.pi ^ 1 * 𝓜.D x))
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity 1)) {Λ : ℕ → Finset X}
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {k₀ : ℕ}
    (h : ∀ k ≥ k₀, ∀ x, ((Λ k : Set X) ∩ ball x (r / √k)).ncard / (k * ν.real (ball x (r / √k))) <
      criticalDensity 1 - ε) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ M η : ℝ, 0 ≤ M → 0 < η → ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ k ≥ k₁, ∀ y : X,
      ∀ z : Cn 1, ‖z‖ ≤ M → ((𝓜.pull y k (Λ k) ∩ ball z (r / a y - η)).ncard : ℝ) ≤
        (1 - c) * (r / a y) ^ 2 := by
  have hcrit : 0 < criticalDensity 1 := by
    unfold criticalDensity
    positivity
  have hC : 0 < 𝓜.C := one_pos.trans_le 𝓜.one_le_C
  have hsC : 0 < √𝓜.C := Real.sqrt_pos.2 hC
  set crit := criticalDensity 1
  set c := min ε crit / (2 * crit) with hc
  have hc0 : 0 < c := div_pos (lt_min hε hcrit) (by positivity)
  have hc1 : c ≤ 1 / 2 := by
    rw [hc, div_le_iff₀ (by positivity)]
    linarith [min_le_right ε crit]
  refine ⟨c, hc0, hc1.trans_lt (by norm_num), fun M η hM hη ↦ ?_⟩
  set gmin := (r / √𝓜.C) ^ 2
  have hgmin0 : 0 < gmin := by positivity
  set e := c * gmin / 4 with he
  have he0 : 0 < e := by positivity
  obtain ⟨k₂, hk₂, hν2⟩ := 𝓜.exists_abs_nu_sub_le hP hiso hβ hν hr he0
  obtain ⟨τ, hτ, hτg⟩ := 𝓜.exists_abs_sq_div_sub_le hP hiso hβ r he0
  obtain ⟨k₃, hk₃, hbal⟩ := 𝓜.exists_isotropic_balls hiso rfl hr hM
    (mul_pos hη (inv_pos.2 hsC))
  have h4 : Tendsto (fun k : ℕ ↦ √(k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨k₄, hk₄⟩ := eventually_atTop.1 (h4.eventually_gt_atTop (𝓜.C * M / τ))
  refine ⟨max k₀ (max k₂ (max k₃ k₄)), hk₂.trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun k hk y z hz ↦ ?_⟩
  simp only [ge_iff_le, max_le_iff] at hk
  obtain ⟨hk0', hk2, hk3, hk4⟩ := hk
  have hk1 : 1 ≤ k := hk₃.trans hk3
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk1)
  obtain ⟨hzr, -, hdown⟩ := hbal k hk3 y z hz
  set x := 𝓜.T y k z
  obtain ⟨ha1, ha2, -⟩ := 𝓜.le_isotropic hiso rfl y
  have ha0 : 0 < a y := (hiso.1 y (mem_univ y)).1
  have hxy : dist x y < τ := by
    have h1 := 𝓜.sqrt_mul_dist_T_le y hk1 (w := z) (w' := 0) hzr
      (by rw [norm_zero]; exact mul_pos 𝓜.r₀_pos hsk)
    rw [𝓜.T_zero', dist_zero_right] at h1
    have h2 := (div_lt_iff₀ hτ).1 (hk₄ k hk4)
    have h3 := mul_le_mul_of_nonneg_left hz hC.le
    exact lt_of_mul_lt_mul_left (show √(k : ℝ) * dist x y < √k * τ by linarith) hsk.le
  have hmaps : MapsTo (𝓜.T y k) (𝓜.pull y k (Λ k) ∩ ball z (r / a y - η))
      ((Λ k : Set X) ∩ ball x (r / √k)) := by
    rintro w ⟨hw, hwz⟩
    refine ⟨hw.2, mem_ball.2 (hdown w ?_).2⟩
    rw [mem_ball, dist_eq_norm] at hwz
    refine hwz.trans_le ?_
    rw [sub_div]
    refine sub_le_sub_left ((div_le_iff₀ ha0).2 ?_) _
    exact mul_le_mul_of_nonneg_left ha1 hη.le
  have hcard : (𝓜.pull y k (Λ k) ∩ ball z (r / a y - η)).ncard ≤
      ((Λ k : Set X) ∩ ball x (r / √k)).ncard :=
    ncard_le_ncard_of_injOn _ hmaps ((𝓜.injOn_T (mem_univ y) k).mono fun w hw ↦ hw.1.1)
      ((Λ k).finite_toSet.inter_of_left _)
  refine (Nat.cast_le.2 hcard).trans ?_
  have hd := h k hk0' x
  set N : ℝ := ((((Λ k : Set X) ∩ ball x (r / √k)).ncard : ℕ) : ℝ)
  set m := (k : ℝ) * ν.real (ball x (r / √k)) with hm
  have h1 := abs_le.1 (hν2 k hk2 x)
  have h2 := abs_le.1 (hτg x y hxy)
  have hg : gmin ≤ (r / a y) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hr.le ha0 ha2) 2
  have hegm : e ≤ gmin / 8 := by
    rw [he]
    have := mul_le_mul_of_nonneg_right hc1 hgmin0.le
    linarith
  have hm0 : 0 < m := by
    have : 0 < crit * m := by linarith [h1.1, h2.1]
    exact pos_of_mul_pos_right this hcrit.le
  rw [div_lt_iff₀ hm0] at hd
  have h3 : (crit - ε) * m ≤ (1 - 2 * c) * (crit * m) := by
    have : (1 - 2 * c) * (crit * m) = (crit - min ε crit) * m := by
      rw [hc]
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) _) hm0.le
  have h4 : crit * m ≤ (r / a y) ^ 2 + 2 * e := by linarith [h1.2, h2.2]
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 - 2 * c by linarith)
  have h6 := mul_le_mul_of_nonneg_left hg hc0.le
  have h7 : (1 - 2 * c) * (2 * e) ≤ 2 * e := by
    have := mul_nonneg (mul_nonneg zero_le_two hc0.le) (mul_nonneg zero_le_two he0.le)
    linarith
  linarith [show 2 * e = c * gmin / 2 by rw [he]; ring]

end Density

end LocalModel

end FM
