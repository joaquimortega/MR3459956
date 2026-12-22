/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Equidistribution

/-!
# The Kantorovich–Wasserstein distance (Section 7.3)

Theorem 2 for section systems.
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace FM

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure]
  {S : SectionSystem X} {n : ℕ} {β : X → ℝ}

omit [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- Half of (42): Lipschitz functions give lower bounds of the distance. -/
theorem ofReal_integral_sub_le_wasserstein {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : X → ℝ} (hf : LipschitzWith 1 f) :
    ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) ≤ wasserstein μ ν := by
  sorry

/-- The upper bound in (43), for the couplings of the proof of Theorem 2: here `ρ` is the complex
measure `∑ₐ δₐ × (w a) dV`. -/
theorem wasserstein_le_of_complex_coupling {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {F : Finset X} {w : X → X → ℂ} (hw : ∀ a ∈ F, Integrable (w a) V)
    (hμ : ∀ f : X → ℝ, Continuous f → ∫ x, f x ∂μ = (∑ a ∈ F, f a * ∫ y, w a y ∂V).re)
    (hν : ∀ f : X → ℝ, Continuous f → ∫ x, f x ∂ν = (∫ y, f y * ∑ a ∈ F, w a y ∂V).re) :
    wasserstein μ ν ≤ ENNReal.ofReal (∑ a ∈ F, ∫ y, dist a y * ‖w a y‖ ∂V) := by
  sorry

/-- The total variation controls the distance: here for the densities `f` and `g`. -/
theorem wasserstein_withDensity_le {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hf1 : ∫ x, f x ∂V = 1) (hg1 : ∫ x, g x ∂V = 1) :
    wasserstein (V.withDensity fun x ↦ ENNReal.ofReal (f x))
      (V.withDensity fun x ↦ ENNReal.ofReal (g x)) ≤
        ENNReal.ofReal (diam (univ : Set X) * ∫ x, |f x - g x| ∂V) := by
  sorry

/-- **Theorem 2**, lower bound, for all sets with at most `D kⁿ` points. -/
theorem le_wasserstein (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n)) (hβ : Continuous β)
    {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x)) (D : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ F : Finset X, F.Nonempty → (F.card : ℝ) ≤ D * (k : ℝ) ^ n →
      ENNReal.ofReal (c / √k) ≤ wasserstein (pointMeasure F) ν := by
  sorry

/-- **Theorem 2**, upper bound. -/
theorem wasserstein_le [Nonempty X] (hV : VolumeBounds V (2 * n)) (hP : S.IsPositive V n β)
    {ν : Measure X} (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n)) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ F, IsFeketeSet (S.H k) F →
      wasserstein (pointMeasure F) ((ν univ)⁻¹ • ν) ≤ ENNReal.ofReal (C / √k) := by
  sorry

end FM
