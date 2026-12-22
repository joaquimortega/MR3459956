/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Defs
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# The volume of the metric

The definition of the volume in coordinates agrees with the Riemannian volume of Tau Ceti, and the
estimates for the volume of balls and shells, among them (37).
-/

public section

open MeasureTheory Metric Set Filter Module Bundle TauCeti
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Cn n) X]
  [IsManifold 𝓘(ℂ, Cn n) ∞ X]
  [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] {V : Measure X}

/-- The volume exists and is unique. -/
theorem existsUnique_isVolume : ∃! V : Measure X, IsVolume n V := by
  sorry

theorem IsVolume.isFiniteMeasure (hV : IsVolume n V) : IsFiniteMeasure V := by
  sorry

theorem IsVolume.isOpenPosMeasure (hV : IsVolume n V) : V.IsOpenPosMeasure := by
  sorry

/-- Formula (37) and the size of the balls. -/
theorem IsVolume.volumeBounds (hn : 1 ≤ n) (hV : IsVolume n V) : VolumeBounds V (2 * n) := by
  sorry

/-- Small balls have asymptotically the volume of Euclidean balls ([Blü90, Lemma 2]; the paper has
the error `O(r²)`, which is not needed). -/
theorem IsVolume.tendsto_volume_ball (hn : 1 ≤ n) (hV : IsVolume n V) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ → ∀ x : X,
      |V.real (ball x r) - volume.real (ball (0 : Cn n) r)| ≤
        ε * volume.real (ball (0 : Cn n) r) := by
  sorry

end FM
