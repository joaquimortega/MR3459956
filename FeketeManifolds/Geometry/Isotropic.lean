/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Volume
public import FeketeManifolds.Model.Defs
import FeketeManifolds.Geometry.Isotropic.Uniform
import FeketeManifolds.Geometry.Isotropic.Density
import FeketeManifolds.Geometry.Isotropic.Distance

/-!
# Hermitian metrics in dimension one are conformal

In complex dimension one a hermitian metric is conformal, hence the holomorphic charts `T₀ x` of a
local model multiply the lengths by a factor `μ_x(z)` (`Isotropic/Factor.lean`). The factors are
continuous at `0`, uniformly in `x` (`Isotropic/Uniform.lean`), the density of the volume is
`μ_x(0)²` (`Isotropic/Density.lean`), and `dist (T₀ x z) (T₀ x z') = (μ_x(0) + o(1)) ‖z - z'‖`
(`Isotropic/Distance.lean`). So the local model is isotropic with `a x = μ_x(0)`.

## Implementation notes

* The argument is the one of `blueprint/B_geometry.md`, B10. The lower bound of the distance lifts
  a short path through `T₀ x`, and the lift is `C¹` by the inverse function theorem.
* The uniform bound for the derivative of the factor is Schwarz's lemma for the derivative of the
  coordinate of `T₀ x` in a chart of a good atlas (in place of Cauchy's estimate).
-/

public section

open MeasureTheory Metric Set Filter Module Bundle FM.Isotropic
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Cn 1) X]
  [IsManifold 𝓘(ℂ, Cn 1) ∞ X]
  [IsManifold 𝓘(ℝ, Cn 1) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn 1) ∞ (Cn 1) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn 1) X] [MeasurableSpace X] [BorelSpace X] {V : Measure X}

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- In dimension one the hermitian metric is conformal to the Euclidean metric in the limit. -/
theorem LocalModel.exists_isIsotropic {S : SectionSystem X} (hV : IsVolume 1 V)
    (hH : IsHermitianMetric 1 X) (𝓜 : LocalModel S V 1 univ)
    (hT : ∀ x, ∀ z ∈ ball (0 : Cn 1) 𝓜.r₀,
      MDifferentiableAt 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) (𝓜.T₀ x) z) :
    ∃ a : X → ℝ, 𝓜.IsIsotropic a := by
  have hC : (0 : ℝ) < 𝓜.C := one_pos.trans_le 𝓜.one_le_C
  set a : X → ℝ := fun x ↦ confFactor (𝓜.T₀ x) 0
  have h0 : (0 : Cn 1) ∈ ball (0 : Cn 1) 𝓜.r₀ := mem_ball_self 𝓜.r₀_pos
  have hsq (x : X) : 𝓜.D x = a x ^ 2 := J_eq_confFactor_sq hV hH 𝓜 hT x
  -- the conformal factor is bounded below
  set a₀ : ℝ := √𝓜.C⁻¹
  have ha₀0 : 0 < a₀ := Real.sqrt_pos.2 (inv_pos.2 hC)
  have hlow (x : X) : a₀ ≤ a x := by
    have h1 := (𝓜.J_mem x (mem_univ x) 0 h0).1
    have h2 : 𝓜.J₀ x 0 = a x ^ 2 := hsq x
    rw [h2] at h1
    exact (Real.sqrt_le_iff).2 ⟨norm_nonneg _, h1⟩
  refine ⟨a, fun x _ ↦ ⟨ha₀0.trans_le (hlow x), by rw [mul_one]; exact hsq x⟩,
    fun M ε hε ↦ ?_⟩
  set M' := max M 0
  have hM'0 : 0 ≤ M' := le_max_right _ _
  set η := min (ε / (2 * M' + 1)) (a₀ / 2)
  have hη0 : 0 < η := lt_min (div_pos hε (by linarith)) (half_pos ha₀0)
  obtain ⟨δ, hδ, hδr, hunif⟩ := exists_uniform_confFactor hV hH 𝓜 hT hη0
  obtain ⟨𝒜, -⟩ := exists_goodAtlas hV (ι := Unit) (U := fun _ ↦ (univ : Set X))
    (fun _ ↦ isOpen_univ) fun x ↦ ⟨(), mem_univ x⟩
  obtain ⟨r, hr, -, hmaps⟩ := exists_radius 𝒜 𝓜
  set δ' := min δ r
  have hδ'0 : 0 < δ' := lt_min hδ hr
  set t := δ' / (8 * 𝓜.C ^ 2)
  have ht0 : 0 < t := by positivity
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((M' / t) ^ 2)
  refine ⟨k₀ + 1, Nat.le_add_left _ _, fun k hk x _ w w' hw hw' ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by
    have : 0 < k := by omega
    exact_mod_cast this
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hMt : M' / t < √k := by
    refine Real.lt_sqrt_of_sq_lt (hk₀.trans_le ?_)
    exact_mod_cast Nat.le_of_succ_le hk
  have hmem (v : Cn 1) (hv : ‖v‖ ≤ M) : (√(k : ℝ))⁻¹ • v ∈ ball (0 : Cn 1) t := by
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hsk.le,
      inv_mul_lt_iff₀ hsk]
    exact (hv.trans (le_max_left _ _)).trans_lt ((div_lt_iff₀ ht0).1 hMt)
  obtain ⟨j, hj⟩ := hmaps x
  have hbounds := dist_bounds hH 𝓜 hT x (a := a x) (η := η) hδ'0 ((min_le_left _ _).trans hδr)
    (lt_of_le_of_lt (min_le_right _ _) ((half_lt_self ha₀0).trans_le (hlow x)))
    (fun z hz ↦ hunif x z (ball_subset_ball (min_le_left _ _) hz)) hη0.le (𝒜.mem_atlas j)
    (fun z hz ↦ (hj z (ball_subset_ball (min_le_right _ _) hz)).1) (hmem w hw) (hmem w' hw')
  have hdist : dist ((√(k : ℝ))⁻¹ • w) ((√(k : ℝ))⁻¹ • w') = (√(k : ℝ))⁻¹ * dist w w' := by
    rw [dist_smul₀, norm_inv, Real.norm_of_nonneg hsk.le]
  rw [hdist] at hbounds
  have hww : dist w w' ≤ 2 * M' := by
    have := dist_le_norm_add_norm w w'
    linarith [le_max_left M 0]
  unfold LocalModel.T
  set d := dist (𝓜.T₀ x ((√(k : ℝ))⁻¹ • w)) (𝓜.T₀ x ((√(k : ℝ))⁻¹ • w'))
  have heq : √k * d - a x * dist w w' = √k * (d - a x * ((√(k : ℝ))⁻¹ * dist w w')) := by
    field_simp
  rw [heq, abs_mul, abs_of_pos hsk]
  refine (mul_le_mul_of_nonneg_left hbounds hsk.le).trans ?_
  have h2 : √k * (η * ((√(k : ℝ))⁻¹ * dist w w')) = η * dist w w' := by field_simp
  rw [h2]
  have h3 : η * (2 * M' + 1) ≤ ε := (le_div_iff₀ (by linarith)).1 (min_le_left _ _)
  nlinarith [mul_le_mul_of_nonneg_left hww hη0.le]

end FM
