/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Positive

/-!
# Semipositive line bundles with a point of positive curvature

If `X` has a positive line bundle `A` (that is, `X` is projective) and `L` is semipositive and
positive at a point, then `L` is big: some `Lᴺ ⊗ A⁻¹` has a nonzero section. The paper quotes this
from Siu ([Siu84], [MM07, Theorem 2.3.30]). It replaces the singular metric `φ_s` of the paper, and
gives Lemma 16 for `L`.
-/

public section

open MeasureTheory Metric Set Filter Module Bundle
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Cn n) X]
  [IsManifold 𝓘(ℂ, Cn n) ∞ X]
  [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] {V : Measure X}

/-- `L` is big. -/
theorem exists_section_pow_tensor_dual [Nonempty X] (hn : 1 ≤ n) (hV : IsVolume n V)
    {A L : HermitianLineBundle n X} (hA : A.IsPositive) (hL : L.IsSemipositive) {x₀ : X}
    (hx : L.IsPositiveAt x₀) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ σ ∈ ((L.pow N).tensor A.dual).sections, σ ≠ 0 := by
  sorry

/-- **Lemma 16** for semipositive line bundles, near some point of positive curvature. -/
theorem HermitianLineBundle.IsSemipositive.exists_localModel (hn : 1 ≤ n) (hV : IsVolume n V)
    {A L : HermitianLineBundle n X} (hA : A.IsPositive) (hL : L.IsSemipositive) {x₀ : X}
    (hx : L.IsPositiveAt x₀) {N : ℕ} (hN : 1 ≤ N)
    (hσ : ∃ σ ∈ ((L.pow N).tensor A.dual).sections, σ ≠ 0) :
    ∃ (x : X) (𝓜 : LocalModel L.system V n {x}), 𝓜.HasApprox := by
  sorry

end FM
