/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Defs
public import TauCeti.Analysis.Complex.Wirtinger.WholeSpace

/-!
# A finite atlas with uniform estimates

`X` is covered by finitely many coordinate balls. On larger concentric balls the distance is
comparable to the Euclidean one, and the volume has a density bounded above and below. All
constants in the geometric part depend only on such an atlas.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle TauCeti
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- A finite atlas of `X` by coordinate balls. In the chart `j` the ball of centre `c j` and radius
`ρ` covers the part of `X` that belongs to `j`; everything is defined up to the radius `4ρ`. -/
structure GoodAtlas (n : ℕ) (X : Type*) [MetricSpace X] [MeasurableSpace X]
    [ChartedSpace (Cn n) X] (V : Measure X) where
  /-- The number of charts. -/
  N : ℕ
  /-- The charts. -/
  e : Fin N → OpenPartialHomeomorph X (Cn n)
  /-- The centres. -/
  c : Fin N → Cn n
  /-- The radius. -/
  ρ : ℝ
  /-- The density of the volume. -/
  w : Fin N → Cn n → ℝ
  /-- The constant. -/
  A : ℝ
  ρ_pos : 0 < ρ
  one_le_A : 1 ≤ A
  mem_atlas : ∀ j, e j ∈ atlas (Cn n) X
  closedBall_subset : ∀ j, closedBall (c j) (4 * ρ) ⊆ (e j).target
  cover : ∀ x, ∃ j, x ∈ (e j).source ∧ e j x ∈ ball (c j) ρ
  dist_le : ∀ j, ∀ z ∈ closedBall (c j) (4 * ρ), ∀ z' ∈ closedBall (c j) (4 * ρ),
    dist ((e j).symm z) ((e j).symm z') ≤ A * dist z z'
  le_dist : ∀ j, ∀ z ∈ closedBall (c j) (4 * ρ), ∀ z' ∈ closedBall (c j) (4 * ρ),
    dist z z' ≤ A * dist ((e j).symm z) ((e j).symm z')
  surj : ∀ j, ∀ z ∈ closedBall (c j) (3 * ρ), ∀ y, dist ((e j).symm z) y < ρ / A →
    ∃ z' ∈ ball (c j) (4 * ρ), (e j).symm z' = y
  contDiffOn_w : ∀ j, ContDiffOn ℝ ∞ (w j) (e j).target
  w_mem : ∀ j, ∀ z ∈ closedBall (c j) (4 * ρ), A⁻¹ ≤ w j z ∧ w j z ≤ A
  volume_eq : ∀ j, ∀ s ⊆ (e j).source, MeasurableSet s →
    V s = ∫⁻ z in e j '' s, ENNReal.ofReal (w j z)

section

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Cn n) X]
  [IsManifold 𝓘(ℂ, Cn n) ∞ X]
  [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] {V : Measure X}

/-- Good atlases exist, subordinate to any open cover. -/
theorem exists_goodAtlas (hn : 1 ≤ n) (hV : IsVolume n V) {ι : Type*} {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) :
    ∃ (𝒜 : GoodAtlas n X V) (i : Fin 𝒜.N → ι),
      ∀ j, (𝒜.e j).symm '' closedBall (𝒜.c j) (4 * 𝒜.ρ) ⊆ U (i j) := by
  sorry

end

end FM
