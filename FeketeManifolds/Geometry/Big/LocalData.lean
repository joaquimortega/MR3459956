/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Big.Spot
public import FeketeManifolds.Geometry.Normal
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# The data of the local model for a semipositive bundle

A point of positive curvature where the section of `Lᴺ ⊗ A⁻¹` does not vanish, the normal
coordinates there and the two-step correction in the same chart.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Cn n) X]
  [IsManifold 𝓘(ℂ, Cn n) ∞ X]
  [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] {V : Measure X}

omit [CompactSpace X] [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] in
omit [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)] in
/-- Positivity of the Levi form in one chart and frame gives positivity of the curvature. -/
theorem isPositiveAt_of_levi {L : HermitianLineBundle n X} {e : OpenPartialHomeomorph X (Cn n)}
    (he : e ∈ atlas (Cn n) X) {y : X} (hy : y ∈ e.source) {i : L.ι} (hi : y ∈ L.U i)
    (h : ∀ v, v ≠ 0 → 0 < levi (L.φ i ∘ e.symm) (e y) v) : L.IsPositiveAt y := by
  intro i' hi' v hv
  have hy' := mem_chart_source (Cn n) y
  rw [HermitianLineBundle.curvature,
    levi_chart_change L (chart_mem_atlas (Cn n) y) he hy' hy hi' hi]
  refine h _ fun h0 ↦ hv ?_
  exact injective_fderiv_transition (chart_mem_atlas (Cn n) y) he hy' hy
    (h0.trans (map_zero _).symm)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)] in
/-- There is a point where the curvature of `L` is positive and a given nonzero section does not
vanish. -/
theorem exists_isPositiveAt_ne_zero {L M : HermitianLineBundle n X} {x₀ : X}
    (hx : L.IsPositiveAt x₀) {σ : M.ι → X → ℂ} (hσ : σ ∈ M.sections) (hσ0 : σ ≠ 0) :
    ∃ x, L.IsPositiveAt x ∧ ∃ a, x ∈ M.U a ∧ σ a x ≠ 0 := by
  have := preconnectedSpace_of_isRiemannianManifold (n := n) (X := X)
  set e := chartAt (Cn n) x₀
  have heat : e ∈ atlas (Cn n) X := chart_mem_atlas (Cn n) x₀
  have hxe : x₀ ∈ e.source := mem_chart_source (Cn n) x₀
  obtain ⟨a, ha⟩ := L.exists_mem_U x₀
  obtain ⟨b, hb⟩ := M.exists_mem_U x₀
  obtain ⟨r, c, hr, hc, -, hlev⟩ := exists_le_levi_of_isPositiveAt hx heat hxe ha
  set O : Set X := (e.source ∩ e ⁻¹' ball (e x₀) r) ∩ L.U a ∩ M.U b
  have hOo : IsOpen O := ((e.isOpen_inter_preimage isOpen_ball).inter (L.isOpen_U a)).inter
    (M.isOpen_U b)
  have hxO : x₀ ∈ O := ⟨⟨⟨hxe, mem_ball_self hr⟩, ha⟩, hb⟩
  obtain ⟨x, hxO', hσx⟩ := exists_ne_zero_of_mem_sections M hσ hσ0 hOo ⟨x₀, hxO⟩
    (i := b) fun y hy ↦ hy.2
  obtain ⟨⟨⟨hxs, hxb⟩, hxa⟩, hxM⟩ := hxO'
  refine ⟨x, isPositiveAt_of_levi heat hxs hxa fun v hv ↦ ?_, b, hxM, hσx⟩
  refine lt_of_lt_of_le ?_ (hlev _ (ball_subset_closedBall hxb) v)
  exact mul_pos hc (pow_pos (norm_pos_iff.2 hv) 2)

/-- The data of the local model: normal coordinates at one point `x`, the two-step correction in
the same chart and frame, and the section `σ` of `Lᴺ ⊗ A⁻¹` near `x`. -/
structure SemiData (L A : HermitianLineBundle n X) (V : Measure X) (N : ℕ)
    (σ : L.ι × A.ι → X → ℂ) where
  /-- The point. -/
  x : X
  /-- The good atlas. -/
  𝒜 : GoodAtlas n X V
  /-- The normal coordinates. -/
  𝓒 : NormalCharts L 𝒜 {x}
  /-- The local model. -/
  𝓜 : LocalModel L.system V n {x}
  r₀_le : 𝓜.r₀ ≤ 𝓒.r₀
  T_eq : ∀ z, 𝓜.T₀ x z = (𝒜.e (𝓒.j x)).symm (𝒜.e (𝓒.j x) x + 𝓒.A x z)
  frame_eq : ∀ z ∈ ball (0 : Cn n) 𝓜.r₀, ∀ k : ℕ, ∀ s ∈ (L.pow k).sections,
    𝓜.fr₀ x z ^ k * (L.pow k).val s (𝓜.T₀ x z) =
      s (𝓒.i x) (𝓜.T₀ x z) * Complex.exp (-k * 𝓒.q x z)
  /-- The data of the two-step correction. -/
  S : Spot L A V
  S_e : S.e = 𝒜.e (𝓒.j x)
  S_i : S.i₀.1 = 𝓒.i x
  S_c : S.c = 𝒜.e (𝓒.j x) x
  σ_ne : σ S.i₀ x ≠ 0
  x_mem : x ∈ L.U S.i₀.1 ∩ A.U S.i₀.2

/-- The data of the local model exist. -/
theorem nonempty_semiData (hV : IsVolume n V) {A L : HermitianLineBundle n X}
    (hA : A.IsPositive) (hL : L.IsSemipositive) {x₀ : X} (hx : L.IsPositiveAt x₀) {N : ℕ}
    {σ : L.ι × A.ι → X → ℂ} (hσ : σ ∈ ((L.pow N).tensor A.dual).sections) (hσ0 : σ ≠ 0) :
    Nonempty (SemiData L A V N σ) := by
  classical
  obtain ⟨x, hxpos, a, haU, hσx⟩ := exists_isPositiveAt_ne_zero
    (M := (L.pow N).tensor A.dual) hx hσ hσ0
  obtain ⟨𝒜, i, hi⟩ := exists_goodAtlas (n := n) hV
    (U := fun p : L.ι × A.ι ↦ L.U p.1 ∩ A.U p.2) (fun p ↦ (L.isOpen_U _).inter (A.isOpen_U _))
    fun y ↦ by
      obtain ⟨a, ha⟩ := L.exists_mem_U y
      obtain ⟨b, hb⟩ := A.exists_mem_U y
      exact ⟨(a, b), ha, hb⟩
  obtain ⟨𝓒⟩ := exists_normalCharts L 𝒜 (i := fun j ↦ (i j).1)
    (fun j y hy ↦ (hi j hy).1) (isCompact_singleton (x := x)) fun y hy ↦ by
      rw [mem_singleton_iff.1 hy]
      exact hxpos
  obtain ⟨𝓜, hr, hT, hfr⟩ := 𝓒.exists_localModel
  have hx1 : x ∈ ({x} : Set X) := rfl
  set j := 𝓒.j x
  set i' : Fin 𝒜.N → L.ι × A.ι := Function.update i j (𝓒.i x, (i j).2) with hi'
  have hsub : ∀ l, (𝒜.e l).symm '' closedBall (𝒜.c l) (4 * 𝒜.ρ) ⊆
      L.U (i' l).1 ∩ A.U (i' l).2 := by
    intro l
    rcases eq_or_ne l j with h | h
    · subst h
      rw [hi', Function.update_self]
      exact subset_inter (𝓒.image_subset x hx1) fun y hy ↦ (hi _ hy).2
    · rw [hi', Function.update_of_ne h]
      exact hi l
  have hxs := 𝓒.mem_source x hx1
  have hxb := 𝓒.mem_ball x hx1
  obtain ⟨m₁, hm⟩ := exists_spot_at hA hL 𝒜 i' hsub j hxpos hxs hxb
  obtain ⟨S, hSe, hSi, hSc, -⟩ := hm m₁ le_rfl
  have hij : i' j = (𝓒.i x, (i j).2) := by rw [hi', Function.update_self]
  have hxU : x ∈ L.U S.i₀.1 ∩ A.U S.i₀.2 := by
    have h := hsub j ⟨𝒜.e j x, closedBall_subset_closedBall (by linarith [𝒜.ρ_pos])
      (ball_subset_closedBall hxb), (𝒜.e j).left_inv hxs⟩
    rwa [hSi]
  refine ⟨⟨x, 𝒜, 𝓒, 𝓜, hr, fun z ↦ hT x hx1 z, fun z hz k s hs ↦ hfr x hx1 z hz k s hs, S, hSe,
    by rw [hSi, hij], hSc, ?_, hxU⟩⟩
  -- the section does not vanish at `x` in the frame of the spot
  have h := hσ.2.1 a S.i₀ x ⟨haU, hxU⟩
  exact fun h0 ↦ hσx (by rw [h, h0, mul_zero])

end FM
