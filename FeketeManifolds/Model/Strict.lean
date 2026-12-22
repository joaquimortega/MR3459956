/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Fock.Uniqueness
public import FeketeManifolds.Abstract.Levels
public import FeketeManifolds.Model.Bergman

/-!
# Strict density conditions (Sections 9.2 and 9.4)

If `Λ` is a sampling array, the sets `Λ k` are still sampling at the levels `(1 + ε) k`, and there
is a similar statement for interpolation. The paper proves this in dimension one with the density
theorems of Seip and Wallstén. With the uniqueness theorems of `Fock.Uniqueness` the same argument
works in all dimensions.
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace FM

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure] {S : SectionSystem X} {n : ℕ}
  {β : X → ℝ}
  {P : Set X}

namespace LocalModel

/-- A sampling array is sampling for the supremum norm at the levels in `[k, (1 + ε) k]`. -/
theorem exists_sup_sampling (𝓜 : LocalModel S V n univ) (hS : S.IsRegular V n) (hM : 𝓜.HasApprox)
    {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ) (h : S.IsSamplingArray V n Λ) :
    ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ k' : ℕ, k ≤ k' →
      (k' : ℝ) ≤ (1 + ε) * k → ∀ s ∈ S.H k', ∀ m : ℝ, 0 ≤ m → (∀ a ∈ Λ k, ‖s a‖ ≤ m) →
        ∀ x, ‖s x‖ ≤ C * m := by
  sorry

/-- The dual inequality of Proposition 3 for an interpolation array, at the levels in
`[(1 - ε) k, k]`. -/
theorem exists_dual_bound (𝓜 : LocalModel S V n univ) (hV : VolumeBounds V (2 * n))
    (hM : 𝓜.HasPeak) (hP : S.IsPositive V n β) {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ)
    (h : S.IsInterpolationArray V n Λ) :
    ∃ ε C : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ k' : ℕ, k' ≤ k →
      (1 - ε) * k ≤ k' → ∀ (a : X → ℂ) (m : ℝ),
        (∀ x, ‖∑ b ∈ Λ k, a b * kernel V (S.H k') x b‖ ≤ m * (k' : ℝ) ^ n) →
          ∀ b ∈ Λ k, ‖a b‖ ≤ C * m := by
  sorry

/-- The strict inequality in Corollary 1 for sampling arrays. -/
theorem lt_lowerDensity [Nonempty X] (𝓜 : LocalModel S V n univ) (hn : 1 ≤ n)
    (hV : VolumeBounds V (2 * n)) (hS : S.IsRegular V n) (hP : S.IsPositive V n β)
    (hM : 𝓜.HasApprox) {ν : Measure X}
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n)) {Λ : ℕ → Finset X}
    (hΛ : IsSeparatedArray Λ) (h : S.IsSamplingArray V n Λ) :
    ENNReal.ofReal (criticalDensity n) < lowerDensity n ν Λ := by
  sorry

/-- The strict inequality in Corollary 1 for interpolation arrays. -/
theorem upperDensity_lt [Nonempty X] (𝓜 : LocalModel S V n univ) (hn : 1 ≤ n)
    (hV : VolumeBounds V (2 * n)) (hS : S.IsRegular V n) (hP : S.IsPositive V n β)
    (hM : 𝓜.HasPeak) {ν : Measure X}
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n)) {Λ : ℕ → Finset X}
    (hΛ : IsSeparatedArray Λ) (h : S.IsInterpolationArray V n Λ) :
    upperDensity n ν Λ < ENNReal.ofReal (criticalDensity n) := by
  sorry

end LocalModel

end FM
