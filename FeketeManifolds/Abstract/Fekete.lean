/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Kernel

/-!
# Fekete points (Section 3) and the arrays `F_{(1±ε)k}` (Section 4)

Lemma 6 is stated with an integer `d` in the place of `ε k`.
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace FM

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure] {H : Submodule ℂ (X → ℂ)}

omit [MeasurableSpace X] [BorelSpace X] in
/-- Fekete configurations exist. -/
theorem exists_isFeketeSet [Nonempty X] (hH : IsSectionSpace H) : ∃ F, IsFeketeSet H F := by
  sorry

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- A Fekete configuration has `dim H` points. -/
theorem IsFeketeSet.card_eq (hH : IsSectionSpace H) {F : Finset X} (hF : IsFeketeSet H F) :
    F.card = finrank ℂ H := by
  sorry

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The Lagrange sections (12), (13), and the expansion of a section in terms of them. -/
theorem IsFeketeSet.exists_lagrange (hH : IsSectionSpace H) {F : Finset X} (hF : IsFeketeSet H F) :
    ∃ l : X → X → ℂ, (∀ a ∈ F, l a ∈ H) ∧ (∀ a ∈ F, l a a = 1) ∧
      (∀ a ∈ F, ∀ b ∈ F, b ≠ a → l a b = 0) ∧ (∀ a ∈ F, ∀ x, ‖l a x‖ ≤ 1) ∧
      ∀ s ∈ H, ∀ x, s x = ∑ a ∈ F, s a * l a x := by
  sorry

variable {S : SectionSystem X} {n : ℕ}

/-- **Lemma 3.** Fekete arrays are separated. -/
theorem SectionSystem.IsRegular.exists_isSeparatedAt (hS : S.IsRegular V n) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ k : ℕ, 1 ≤ k → ∀ F, IsFeketeSet (S.H k) F → IsSeparatedAt δ k F := by
  sorry

/-- **Lemma 6**, interpolation part, with `d = ε k`. -/
theorem isInterpolationFor_fekete (hS : S.IsRegular V n) {β : X → ℝ} (hP : S.IsPositive V n β) :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ k > d, ∀ F, IsFeketeSet (S.H (k - d)) F →
      IsInterpolationFor V (S.H k) ((k : ℝ) ^ n) F (C * (k / d : ℝ) ^ (2 * n)) := by
  sorry

/-- **Lemma 6**, sampling part, with `d = ε k ≤ D k`. -/
theorem isSamplingFor_fekete (hS : S.IsRegular V n) {β : X → ℝ} (hP : S.IsPositive V n β) (D : ℝ) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ k : ℕ, 1 ≤ k → (d : ℝ) ≤ D * k →
      ∀ F, IsFeketeSet (S.H (k + d)) F →
        IsSamplingFor V (S.H k) ((k : ℝ) ^ n) F A (C * (k / d : ℝ) ^ (2 * n)) := by
  sorry

end FM
