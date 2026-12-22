/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Kernel
public import FeketeManifolds.Geometry.Gluing
public import FeketeManifolds.Geometry.Normal
public import FeketeManifolds.Geometry.Regular

/-!
# Positive line bundles: approximation (Lemma 16), peak sections and decay of the kernel (9)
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

/-- **Lemma 16** and peak sections for a positive line bundle, at all points. The measure
`(i∂∂̄φ)ⁿ` has density `β / criticalDensity` with `β = 1 / (πⁿ D)`. -/
theorem HermitianLineBundle.IsPositive.exists_localModel (hn : 1 ≤ n) (hV : IsVolume n V)
    {L : HermitianLineBundle n X} (hL : L.IsPositive) :
    ∃ 𝓜 : LocalModel L.system V n univ, 𝓜.HasApprox ∧ 𝓜.HasPeak ∧
      (∀ x, ∀ z ∈ ball (0 : Cn n) 𝓜.r₀, MDifferentiableAt 𝓘(ℂ, Cn n) 𝓘(ℂ, Cn n) (𝓜.T₀ x) z) ∧
      ∀ ν : Measure X, L.IsCurvatureMeasure ν → ν = V.withDensity fun x ↦
        ENNReal.ofReal (1 / (Real.pi ^ n * 𝓜.D x) / criticalDensity n) := by
  sorry

/-- The estimate (9). -/
theorem HermitianLineBundle.IsPositive.kernel_decay (hn : 1 ≤ n) (hV : IsVolume n V)
    {L : HermitianLineBundle n X} (hL : L.IsPositive) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ x y,
      ‖kernel V (L.system.H k) x y‖ ≤ C * (k : ℝ) ^ n * Real.exp (-c * √k * dist x y) := by
  sorry

end FM
