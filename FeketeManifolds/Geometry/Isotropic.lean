/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Volume
public import FeketeManifolds.Model.Defs

/-!
# Hermitian metrics in dimension one are conformal
-/

public section

open MeasureTheory Metric Set Filter Module Bundle
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Cn 1) X]
  [IsManifold 𝓘(ℂ, Cn 1) ∞ X]
  [IsManifold 𝓘(ℝ, Cn 1) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn 1) ∞ (Cn 1) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn 1) X] [MeasurableSpace X] [BorelSpace X] {V : Measure X}

/-- In dimension one the hermitian metric is conformal to the Euclidean metric in the limit. -/
theorem LocalModel.exists_isIsotropic {S : SectionSystem X} (hV : IsVolume 1 V)
    (hH : IsHermitianMetric 1 X) (𝓜 : LocalModel S V 1 univ)
    (hT : ∀ x, ∀ z ∈ ball (0 : Cn 1) 𝓜.r₀,
      MDifferentiableAt 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) (𝓜.T₀ x) z) :
    ∃ a : X → ℝ, 𝓜.IsIsotropic a := by
  sorry

end FM
