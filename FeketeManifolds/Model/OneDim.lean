/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Fock.OneVariable
public import FeketeManifolds.Abstract.Levels
public import FeketeManifolds.Model.Bergman

/-!
# Dimension one: the density conditions are sufficient (Sections 9.2 and 9.3)

The conditions (47) and (52), and the sufficiency parts of Theorems 8 and 9, for section systems
with isotropic normal coordinates.
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace FM

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure] {S : SectionSystem X}
  {β : X → ℝ}
  {P : Set X}
  {ν : Measure X} {a : X → ℝ}

/-- The sufficiency part of Theorem 8. -/
theorem LocalModel.isSamplingArray_of_density [Nonempty X] (𝓜 : LocalModel S V 1 univ)
    (hS : S.IsRegular V 1) (hP : S.IsPositive V 1 β) (hiso : 𝓜.IsIsotropic a)
    (hβ : ∀ x, β x = 1 / (Real.pi ^ 1 * 𝓜.D x))
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity 1)) {Λ : ℕ → Finset X}
    (hΛ : IsSeparatedArray Λ) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {k₀ : ℕ}
    (h : ∀ k ≥ k₀, ∀ x, criticalDensity 1 + ε <
      ((Λ k : Set X) ∩ ball x (r / √k)).ncard / (k * ν.real (ball x (r / √k)))) :
    S.IsSamplingArray V 1 Λ := by
  sorry

/-- The sufficiency part of Theorem 9. -/
theorem LocalModel.isInterpolationArray_of_density [Nonempty X] (𝓜 : LocalModel S V 1 univ)
    (hV : VolumeBounds V 2) (hS : S.IsRegular V 1) (hP : S.IsPositive V 1 β) (hM : 𝓜.HasApprox)
    (hiso : 𝓜.IsIsotropic a) (hβ : ∀ x, β x = 1 / (Real.pi ^ 1 * 𝓜.D x))
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity 1)) {Λ : ℕ → Finset X}
    (hΛ : IsSeparatedArray Λ) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {k₀ : ℕ}
    (h : ∀ k ≥ k₀, ∀ x, ((Λ k : Set X) ∩ ball x (r / √k)).ncard / (k * ν.real (ball x (r / √k))) <
      criticalDensity 1 - ε) :
    S.IsInterpolationArray V 1 Λ := by
  sorry

end FM
