/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Curvature
public import FeketeManifolds.Geometry.Sections
public import FeketeManifolds.Model.Defs

/-!
# Normal coordinates (Definition 3)

At each point `x` of a compact set `K` where the curvature is positive, an affine change of the
coordinates of a chart and a holomorphic change of frame give the weight `|z|² + O(|z|³)`, with
constants uniform in `x`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

/-- Normal coordinates of `L` at the points of `K`, in the charts of a good atlas. The chart at `x`
is `z ↦ (e j).symm (e j x + A z)` and the frame is the one of index `i`, multiplied by `e^q`. -/
structure NormalCharts {n : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [ChartedSpace (Cn n) X] {V : Measure X} (L : HermitianLineBundle n X) (𝒜 : GoodAtlas n X V)
    (K : Set X) where
  /-- The chart used at `x`. -/
  j : X → Fin 𝒜.N
  /-- The frame used at `x`. -/
  i : X → L.ι
  /-- The linear change of variables. -/
  A : X → Cn n ≃L[ℂ] Cn n
  /-- The logarithm of the change of frame. -/
  q : X → Cn n → ℂ
  /-- The radius. -/
  r₀ : ℝ
  /-- The constant. -/
  C : ℝ
  r₀_pos : 0 < r₀
  one_le_C : 1 ≤ C
  mem_source : ∀ x ∈ K, x ∈ (𝒜.e (j x)).source
  mem_ball : ∀ x ∈ K, 𝒜.e (j x) x ∈ ball (𝒜.c (j x)) 𝒜.ρ
  image_subset : ∀ x ∈ K, (𝒜.e (j x)).symm '' closedBall (𝒜.c (j x)) (4 * 𝒜.ρ) ⊆ L.U (i x)
  norm_A_le : ∀ x ∈ K, ‖(A x : Cn n →L[ℂ] Cn n)‖ ≤ C
  norm_A_symm_le : ∀ x ∈ K, ‖((A x).symm : Cn n →L[ℂ] Cn n)‖ ≤ C
  norm_A_mul_r₀ : ∀ x ∈ K, ∀ z ∈ ball (0 : Cn n) r₀, ‖A x z‖ ≤ 𝒜.ρ
  differentiable_q : ∀ x ∈ K, Differentiable ℂ (q x)
  levi_eq : ∀ x ∈ K, ∀ z, levi (L.φ (i x) ∘ (𝒜.e (j x)).symm) (𝒜.e (j x) x) (A x z) = ‖z‖ ^ 2
  weight : ∀ x ∈ K, ∀ z ∈ ball (0 : Cn n) r₀,
    |L.φ (i x) ((𝒜.e (j x)).symm (𝒜.e (j x) x + A x z)) - 2 * (q x z).re - ‖z‖ ^ 2| ≤
        C * ‖z‖ ^ 3 ∧
      |L.φ (i x) ((𝒜.e (j x)).symm (𝒜.e (j x) x + A x z)) - 2 * (q x z).re - ‖z‖ ^ 2| ≤
        ‖z‖ ^ 2 / 4

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Cn n) X]
  [IsManifold 𝓘(ℂ, Cn n) ∞ X]
  [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] {V : Measure X}

/-- Normal coordinates exist, with uniform constants on compact sets of points of positive
curvature. -/
theorem exists_normalCharts (hn : 1 ≤ n) (L : HermitianLineBundle n X) (𝒜 : GoodAtlas n X V)
    {i : Fin 𝒜.N → L.ι} (hi : ∀ j, (𝒜.e j).symm '' closedBall (𝒜.c j) (4 * 𝒜.ρ) ⊆ L.U (i j))
    {K : Set X} (hK : IsCompact K) (hpos : ∀ x ∈ K, L.IsPositiveAt x) :
    Nonempty (NormalCharts L 𝒜 K) := by
  sorry

/-- The local model given by the normal coordinates: the existence of the frame, with the
properties that are needed to approximate. -/
theorem NormalCharts.exists_localModel (hn : 1 ≤ n) {L : HermitianLineBundle n X}
    {𝒜 : GoodAtlas n X V} {K : Set X} (𝓒 : NormalCharts L 𝒜 K) :
    ∃ 𝓜 : LocalModel L.system V n K, 𝓜.r₀ ≤ 𝓒.r₀ ∧
      (∀ x ∈ K, ∀ z, 𝓜.T₀ x z = (𝒜.e (𝓒.j x)).symm (𝒜.e (𝓒.j x) x + 𝓒.A x z)) ∧
      ∀ x ∈ K, ∀ z ∈ ball (0 : Cn n) 𝓜.r₀, ∀ k : ℕ, ∀ s ∈ (L.pow k).sections,
        𝓜.fr₀ x z ^ k * (L.pow k).val s (𝓜.T₀ x z) =
          s (𝓒.i x) (𝓜.T₀ x z) * Complex.exp (-k * 𝓒.q x z) := by
  sorry

/-- The density of the volume at the centre is the quotient of the volume and the curvature. -/
theorem NormalCharts.D_eq (hn : 1 ≤ n) (hV : IsVolume n V) {L : HermitianLineBundle n X}
    {𝒜 : GoodAtlas n X V} {K : Set X} (𝓒 : NormalCharts L 𝒜 K) (𝓜 : LocalModel L.system V n K)
    (hT : ∀ x ∈ K, ∀ z, 𝓜.T₀ x z = (𝒜.e (𝓒.j x)).symm (𝒜.e (𝓒.j x) x + 𝓒.A x z)) {x : X}
    (hx : x ∈ K) : ∃ i, x ∈ L.U i ∧
      𝓜.D x * (complexHessian (L.φ i ∘ (chartAt (Cn n) x).symm) (chartAt (Cn n) x x)).det.re =
        √(gram n x (chartAt (Cn n) x x)).det := by
  sorry

end FM
