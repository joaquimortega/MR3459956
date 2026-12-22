/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Density
public import FeketeManifolds.Abstract.Fekete

/-!
# Changes of level: Propositions 1 to 4 of Section 9, for section systems of any dimension
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace FM

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure] {S : SectionSystem X} {n : ℕ}
  {β : X → ℝ}

/-- An interpolation set is separated (from Lemma 4 and (10)). -/
theorem exists_isSeparatedAt_of_interpolation (hS : S.IsRegular V n) {C : ℝ} (hC : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ k : ℕ, 1 ≤ k → ∀ Λ : Finset X,
      IsInterpolationFor V (S.H k) ((k : ℝ) ^ n) Λ C → IsSeparatedAt δ k Λ := by
  sorry

/-- **Proposition 1.** If `Λ` is sampling for the supremum norm at the level `k + d`, it is a
sampling set at the level `k`. -/
theorem isSamplingFor_of_sup (hS : S.IsRegular V n) (hP : S.IsPositive V n β) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ k ≥ d, ∀ Λ : Finset X,
      IsSeparatedAt δ k Λ → ∀ M : ℝ, 1 ≤ M →
        (∀ s ∈ S.H (k + d), ∀ m : ℝ, (∀ a ∈ Λ, ‖s a‖ ≤ m) → ∀ x, ‖s x‖ ≤ M * m) →
          IsSamplingFor V (S.H k) ((k : ℝ) ^ n) Λ A (C * M ^ 2 * (k / d : ℝ) ^ (2 * n)) := by
  sorry

/-- **Proposition 2.** A family of sections that is almost a Lagrange family gives interpolation. -/
theorem isInterpolationFor_of_almost_lagrange [DecidableEq X] {H : Submodule ℂ (X → ℂ)}
    (hH : IsSectionSpace H) {K C : ℝ} (hK : 0 < K) (hC : 0 < C) {Λ : Finset X}
    {s : X → X → ℂ} (hs : ∀ a ∈ Λ, s a ∈ H)
    (h1 : ∀ a ∈ Λ, s a a = 1) (h2 : ∀ a ∈ Λ, ∑ b ∈ Λ.erase a, ‖s a b‖ ≤ 1 / 2)
    (h3 : ∀ b ∈ Λ, ∑ a ∈ Λ.erase b, ‖s a b‖ ≤ 1 / 2)
    (h4 : ∀ c : X → ℂ, ∫ x, ‖∑ a ∈ Λ, c a * s a x‖ ^ 2 ∂V ≤ C / K * ∑ a ∈ Λ, ‖c a‖ ^ 2) :
    IsInterpolationFor V H K Λ (4 * C) := by
  sorry

/-- **Proposition 3**, the part that is used: the dual inequality gives Lagrange sections with a
bound of the `L¹` norm. -/
theorem exists_lagrange_of_dual (hV : VolumeBounds V (2 * n)) (hP : S.IsPositive V n β) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ Λ : Finset X, ∀ M : ℝ, 0 < M →
      (∀ (a : X → ℂ) (m : ℝ), (∀ x, ‖∑ b ∈ Λ, a b * kernel V (S.H k) x b‖ ≤ m * (k : ℝ) ^ n) →
        ∀ b ∈ Λ, ‖a b‖ ≤ M * m) →
      ∃ l : X → X → ℂ, (∀ a ∈ Λ, l a ∈ S.H k) ∧ (∀ a ∈ Λ, l a a = 1) ∧
        (∀ a ∈ Λ, ∀ b ∈ Λ, b ≠ a → l a b = 0) ∧
        ∀ a ∈ Λ, ∫ x, ‖l a x‖ ∂V ≤ C * M / (k : ℝ) ^ n := by
  sorry

/-- **Proposition 4.** `L¹` interpolation at the level `k - d` gives interpolation at the level
`k`. -/
theorem isInterpolationFor_of_L1 (hS : S.IsRegular V n) (hP : S.IsPositive V n β) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ k > d, ∀ Λ : Finset X, IsSeparatedAt δ k Λ →
      ∀ (l : X → X → ℂ) (M : ℝ), 1 ≤ M → (∀ a ∈ Λ, l a ∈ S.H (k - d)) → (∀ a ∈ Λ, l a a = 1) →
        (∀ a ∈ Λ, ∀ b ∈ Λ, b ≠ a → l a b = 0) →
        (∀ a ∈ Λ, ∫ x, ‖l a x‖ ∂V ≤ M / ((k - d : ℕ) : ℝ) ^ n) →
          IsInterpolationFor V (S.H k) ((k : ℝ) ^ n) Λ (C * M ^ 2 * (k / d : ℝ) ^ (2 * n)) := by
  sorry

variable {ν : Measure X}

/-- If the sets of a separated array are sampling at the higher levels `(1 + ε) k`, the lower
density is strictly greater than the critical one. -/
theorem lt_lowerDensity_of_sampling_shift [Nonempty X] (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n))
    (hS : S.IsRegular V n) (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n))
    {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ) {ε A B : ℝ} (hε : 0 < ε) (hB : 0 < B) {k₀ : ℕ}
    (h : ∀ k ≥ k₀, IsSamplingFor V (S.H (k + ⌊ε * k⌋₊)) ((k + ⌊ε * k⌋₊ : ℕ) ^ n : ℝ) (Λ k) A B) :
    ENNReal.ofReal (criticalDensity n) < lowerDensity n ν Λ := by
  sorry

/-- If the sets of a separated array are interpolating at the lower levels `(1 - ε) k`, the upper
density is strictly smaller than the critical one. -/
theorem upperDensity_lt_of_interpolation_shift [Nonempty X] (hn : 1 ≤ n)
    (hV : VolumeBounds V (2 * n)) (hS : S.IsRegular V n) (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n))
    {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ) {ε C : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hC : 0 < C)
    {k₀ : ℕ} (h : ∀ k ≥ k₀,
      IsInterpolationFor V (S.H (k - ⌊ε * k⌋₊)) ((k - ⌊ε * k⌋₊ : ℕ) ^ n : ℝ) (Λ k) C) :
    upperDensity n ν Λ < ENNReal.ofReal (criticalDensity n) := by
  sorry

end FM
