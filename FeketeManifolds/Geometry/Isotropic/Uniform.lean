/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Isotropic.Factor
public import FeketeManifolds.Geometry.Atlas

/-!
# Uniform continuity of the conformal factors of the normal coordinates

By Cauchy's estimates in the charts of a finite atlas (Schwarz's lemma for the derivative of the
coordinate), the conformal factors of the charts `T₀ x` of a local model are continuous at `0`,
uniformly in `x`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM.Isotropic

variable {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Cn 1) X]
  [IsManifold 𝓘(ℂ, Cn 1) ∞ X]
  [IsManifold 𝓘(ℝ, Cn 1) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn 1) ∞ (Cn 1) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn 1) X] [MeasurableSpace X] [BorelSpace X] {V : Measure X}

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- The embedding of `ℂ` in `ℂ¹` is an isometry. -/
theorem isometry_smul_e₁ : Isometry fun ζ : ℂ ↦ ζ • e₁ := Isometry.of_dist_eq fun a b ↦ by
  rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul_e₁]

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn 1) ∞ X] [IsManifold 𝓘(ℝ, Cn 1) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn 1) ∞ (Cn 1) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn 1) X] [BorelSpace X] in
/-- A radius such that all the charts `T₀ x` send the ball of this radius into one of the large
balls of a finite atlas. -/
theorem exists_radius {S : SectionSystem X} (𝒜 : GoodAtlas 1 X V)
    (𝓜 : LocalModel S V 1 univ) : ∃ r : ℝ, 0 < r ∧ r ≤ 𝓜.r₀ ∧ ∀ x, ∃ j, ∀ z ∈ ball (0 : Cn 1) r,
      𝓜.T₀ x z ∈ (𝒜.e j).source ∧ 𝒜.e j (𝓜.T₀ x z) ∈ closedBall (𝒜.c j) (4 * 𝒜.ρ) := by
  have hA : (0 : ℝ) < 𝒜.A := one_pos.trans_le 𝒜.one_le_A
  have hC : (0 : ℝ) < 𝓜.C := one_pos.trans_le 𝓜.one_le_C
  have hρ := 𝒜.ρ_pos
  have hr : 0 < min 𝓜.r₀ (𝒜.ρ / (𝒜.A * 𝓜.C)) := lt_min 𝓜.r₀_pos (by positivity)
  refine ⟨_, hr, min_le_left _ _, fun x ↦ ?_⟩
  obtain ⟨j, hxs, hxb⟩ := 𝒜.cover x
  refine ⟨j, fun z hz ↦ ?_⟩
  have hz₀ : z ∈ ball (0 : Cn 1) 𝓜.r₀ := ball_subset_ball (min_le_left _ _) hz
  have h0 : (0 : Cn 1) ∈ ball (0 : Cn 1) 𝓜.r₀ := mem_ball_self 𝓜.r₀_pos
  have hd : dist ((𝒜.e j).symm (𝒜.e j x)) (𝓜.T₀ x z) < 𝒜.ρ / 𝒜.A := by
    rw [(𝒜.e j).left_inv hxs]
    have h := 𝓜.dist_le x (mem_univ x) 0 h0 z hz₀
    rw [𝓜.T_zero x (mem_univ x), dist_zero_left] at h
    refine h.trans_lt ?_
    have hz' : ‖z‖ < 𝒜.ρ / (𝒜.A * 𝓜.C) :=
      (mem_ball_zero_iff.1 hz).trans_le (min_le_right _ _)
    calc 𝓜.C * ‖z‖ < 𝓜.C * (𝒜.ρ / (𝒜.A * 𝓜.C)) := by gcongr
      _ = 𝒜.ρ / 𝒜.A := by field_simp
  obtain ⟨ζ, hζ, hζ'⟩ := 𝒜.surj j _
    (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hxb)) _ hd
  have hζt : ζ ∈ (𝒜.e j).target := 𝒜.closedBall_subset j (ball_subset_closedBall hζ)
  rw [← hζ']
  exact ⟨(𝒜.e j).map_target hζt, by
    rw [(𝒜.e j).right_inv hζt]; exact ball_subset_closedBall hζ⟩

omit [CompactSpace X] [IsManifold 𝓘(ℝ, Cn 1) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn 1) ∞ (Cn 1) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn 1) X] [BorelSpace X] [IsManifold 𝓘(ℂ, Cn 1) ∞ X] in
/-- The coordinate of `T₀ x` in a chart of a finite atlas is uniformly Lipschitz. -/
theorem lipschitzOnWith_coord {S : SectionSystem X} (𝒜 : GoodAtlas 1 X V)
    (𝓜 : LocalModel S V 1 univ) {r : ℝ} (hr₀ : r ≤ 𝓜.r₀) (x : X) (j : Fin 𝒜.N)
    (hx : ∀ z ∈ ball (0 : Cn 1) r, 𝓜.T₀ x z ∈ (𝒜.e j).source ∧
      𝒜.e j (𝓜.T₀ x z) ∈ closedBall (𝒜.c j) (4 * 𝒜.ρ)) :
    LipschitzOnWith (𝒜.A * 𝓜.C).toNNReal (coord (𝒜.e j) (𝓜.T₀ x)) (ball 0 r) := by
  have hA : (0 : ℝ) < 𝒜.A := one_pos.trans_le 𝒜.one_le_A
  have hC : (0 : ℝ) < 𝓜.C := one_pos.trans_le 𝓜.one_le_C
  set h := coord (𝒜.e j) (𝓜.T₀ x) with hh
  have hiso : Isometry fun ζ : ℂ ↦ ζ • e₁ := isometry_smul_e₁
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  rw [Real.coe_toNNReal _ (mul_pos hA hC).le]
  have hmem (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) :
      h t • e₁ ∈ closedBall (𝒜.c j) (4 * 𝒜.ρ) ∧ (𝒜.e j).symm (h t • e₁) = 𝓜.T₀ x (t • e₁) := by
    have h1 := hx _ (smul_e₁_mem_ball ht)
    have h2 : h t • e₁ = 𝒜.e j (𝓜.T₀ x (t • e₁)) := by rw [hh, coord, smul_e₁_self]
    rw [h2]
    exact ⟨h1.2, (𝒜.e j).left_inv h1.1⟩
  have h1 := 𝒜.le_dist j _ (hmem a ha).1 _ (hmem b hb).1
  rw [(hmem a ha).2, (hmem b hb).2, hiso.dist_eq] at h1
  have h2 := 𝓜.dist_le x (mem_univ x) _ (ball_subset_ball hr₀ (smul_e₁_mem_ball ha)) _
    (ball_subset_ball hr₀ (smul_e₁_mem_ball hb))
  rw [hiso.dist_eq] at h2
  rw [mul_assoc]
  exact h1.trans (by gcongr)

omit [CompactSpace X] [IsRiemannianManifold 𝓘(ℝ, Cn 1) X] [BorelSpace X] in
/-- The uniform continuity of the conformal factor at `0`, for the `x` whose chart `T₀ x` takes
values in the chart `j` of the atlas. -/
theorem eventually_confFactor (hH : IsHermitianMetric 1 X) {S : SectionSystem X}
    (𝒜 : GoodAtlas 1 X V) (𝓜 : LocalModel S V 1 univ)
    (hT : ∀ x, ∀ z ∈ ball (0 : Cn 1) 𝓜.r₀,
      MDifferentiableAt 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) (𝓜.T₀ x) z) {η : ℝ} (hη : 0 < η)
    {r : ℝ} (hr : 0 < r) (hr₀ : r ≤ 𝓜.r₀) (j : Fin 𝒜.N) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x,
      (∀ z ∈ ball (0 : Cn 1) r, 𝓜.T₀ x z ∈ (𝒜.e j).source ∧
        𝒜.e j (𝓜.T₀ x z) ∈ closedBall (𝒜.c j) (4 * 𝒜.ρ)) →
      ∀ z ∈ ball (0 : Cn 1) δ, |confFactor (𝓜.T₀ x) z - confFactor (𝓜.T₀ x) 0| ≤ η := by
  have hA : (0 : ℝ) < 𝒜.A := one_pos.trans_le 𝒜.one_le_A
  have hC : (0 : ℝ) < 𝓜.C := one_pos.trans_le 𝓜.one_le_C
  set B : ℝ := 𝒜.A * 𝓜.C
  have hB0 : 0 < B := mul_pos hA hC
  set K : Set ℂ := (fun ζ : ℂ ↦ ζ • e₁) ⁻¹' closedBall (𝒜.c j) (4 * 𝒜.ρ)
  have hiso : Isometry fun ζ : ℂ ↦ ζ • e₁ := isometry_smul_e₁
  have hKc : IsCompact K :=
    hiso.isClosedEmbedding.isCompact_preimage (isCompact_closedBall _ _)
  have hcont : ContinuousOn (chartFactor (𝒜.e j)) K :=
    (continuousOn_chartFactor (𝒜.mem_atlas j)).mono fun ζ hζ ↦ 𝒜.closedBall_subset j hζ
  obtain ⟨Λ₀, hΛ₀⟩ := hKc.exists_bound_of_continuousOn hcont
  set Λ := max Λ₀ 1
  have hΛ : 0 < Λ := lt_max_of_lt_right one_pos
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.1
    (hKc.uniformContinuousOn_of_continuous hcont) (η / (2 * B)) (by positivity)
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < r ∧ B * δ < δ₁ ∧ Λ * (2 * B / r * δ) < η / 2 := by
    refine nhdsWithin_le_nhds ((eventually_lt_nhds hr).and (Filter.Eventually.and ?_ ?_))
    · exact (continuous_const.mul continuous_id).tendsto' 0 0 (by simp)
        |>.eventually_lt_const hδ₁
    · exact (continuous_const.mul (continuous_const.mul continuous_id)).tendsto' 0 0 (by simp)
        |>.eventually_lt_const (half_pos hη)
  filter_upwards [hsmall] with δ ⟨hδr, hδ₁', hδΛ⟩ x hx z hz
  set h := coord (𝒜.e j) (𝓜.T₀ x)
  have hf : ∀ z ∈ ball (0 : Cn 1) r, MDifferentiableAt 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) (𝓜.T₀ x) z :=
    fun z hz ↦ hT x z (ball_subset_ball hr₀ hz)
  have hfe z (hz : z ∈ ball (0 : Cn 1) r) := (hx z hz).1
  have hd : DifferentiableOn ℂ h (ball 0 r) := differentiableOn_coord (𝒜.mem_atlas j) hf hfe
  have hmemK (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) : h t ∈ K := by
    have h1 := hx _ (smul_e₁_mem_ball ht)
    change coord (𝒜.e j) (𝓜.T₀ x) t • e₁ ∈ closedBall (𝒜.c j) (4 * 𝒜.ρ)
    rw [coord, smul_e₁_self]
    exact h1.2
  have hlip : LipschitzOnWith B.toNNReal h (ball 0 r) := lipschitzOnWith_coord 𝒜 𝓜 hr₀ x j hx
  have hderiv (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) : ‖deriv h t‖ ≤ B := by
    have := norm_deriv_le_of_lipschitzOn (isOpen_ball.mem_nhds ht) hlip
    rwa [Real.coe_toNNReal _ hB0.le] at this
  have hz0 : z 0 ∈ ball (0 : ℂ) δ := apply_zero_mem_ball hz
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hzr : z 0 ∈ ball (0 : ℂ) r := ball_subset_ball hδr.le hz0
  have hz' : z ∈ ball (0 : Cn 1) r := ball_subset_ball hδr.le hz
  have hnz : ‖z 0‖ < δ := mem_ball_zero_iff.1 hz0
  have hschwarz : ‖deriv h (z 0) - deriv h 0‖ ≤ 2 * B / r * δ := by
    have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := deriv h) (c := 0) (R₁ := r)
      (R₂ := 2 * B) (hd.deriv isOpen_ball) (fun t ht ↦ by
        rw [mem_closedBall, dist_eq_norm]
        exact (norm_sub_le _ _).trans (by linarith [hderiv t ht, hderiv 0 h00])) hzr
    rw [dist_eq_norm, dist_zero_right] at h1
    exact h1.trans (by gcongr)
  have hlam : |chartFactor (𝒜.e j) (h (z 0)) - chartFactor (𝒜.e j) (h 0)| < η / (2 * B) := by
    refine huc _ (hmemK _ hzr) _ (hmemK _ h00) ?_
    refine (hlip.dist_le_mul _ hzr _ h00).trans_lt ?_
    rw [Real.coe_toNNReal _ hB0.le, dist_zero_right]
    exact lt_of_le_of_lt (by gcongr) hδ₁'
  have hconf (w : Cn 1) (hw : w ∈ ball (0 : Cn 1) r) :
      confFactor (𝓜.T₀ x) w = chartFactor (𝒜.e j) (h (w 0)) * ‖deriv h (w 0)‖ := by
    rw [confFactor, nrm_mfderiv_eq hH (𝒜.mem_atlas j) hf hfe hw, norm_e₁, mul_one]
  rw [hconf z hz', hconf 0 (mem_ball_self hr), show (0 : Cn 1) 0 = 0 from rfl]
  have hΛ0 : |chartFactor (𝒜.e j) (h 0)| ≤ Λ := (hΛ₀ _ (hmemK _ h00)).trans (le_max_left _ _)
  have hsplit : ∀ a b c d : ℝ, a * c - b * d = (a - b) * c + b * (c - d) := fun _ _ _ _ ↦ by
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_norm]
  have h1 : |chartFactor (𝒜.e j) (h (z 0)) - chartFactor (𝒜.e j) (h 0)| * ‖deriv h (z 0)‖ ≤
      η / (2 * B) * B := mul_le_mul hlam.le (hderiv _ hzr) (norm_nonneg _) (by positivity)
  have h2 : |chartFactor (𝒜.e j) (h 0)| * |‖deriv h (z 0)‖ - ‖deriv h 0‖| ≤
      Λ * (2 * B / r * δ) :=
    mul_le_mul hΛ0 ((abs_norm_sub_norm_le _ _).trans hschwarz) (abs_nonneg _) hΛ.le
  have h3 : η / (2 * B) * B = η / 2 := by field_simp
  linarith

omit [BorelSpace X] in
/-- The conformal factors of the charts `T₀ x` are continuous at `0`, uniformly in `x`. -/
theorem exists_uniform_confFactor (hV : IsVolume 1 V) (hH : IsHermitianMetric 1 X)
    {S : SectionSystem X} (𝓜 : LocalModel S V 1 univ)
    (hT : ∀ x, ∀ z ∈ ball (0 : Cn 1) 𝓜.r₀,
      MDifferentiableAt 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) (𝓜.T₀ x) z) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 𝓜.r₀ ∧ ∀ x, ∀ z ∈ ball (0 : Cn 1) δ,
      |confFactor (𝓜.T₀ x) z - confFactor (𝓜.T₀ x) 0| ≤ η := by
  obtain ⟨𝒜, -⟩ := exists_goodAtlas hV (ι := Unit) (U := fun _ ↦ (univ : Set X))
    (fun _ ↦ isOpen_univ) fun x ↦ ⟨(), mem_univ x⟩
  obtain ⟨r, hr, hr₀, hmaps⟩ := exists_radius 𝒜 𝓜
  have hev j := eventually_confFactor hH 𝒜 𝓜 hT hη hr hr₀ j
  obtain ⟨δ, ⟨hδj, hδr⟩, hδ⟩ := (((eventually_all.2 hev).and
    (nhdsWithin_le_nhds (eventually_lt_nhds hr))).and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, hδr.le.trans hr₀, fun x z hz ↦ ?_⟩
  obtain ⟨j, hj⟩ := hmaps x
  exact hδj j x hj z hz

end FM.Isotropic
