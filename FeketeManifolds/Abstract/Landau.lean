/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Kernel

/-!
# Landau's inequalities (Section 5)

Lemmas 7 to 11 of the paper.
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace FM

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure] {H : Submodule ℂ (X → ℂ)}

/-- The spectral decomposition of the concentration operator: the eigenvalues lie in `[0, 1]`. -/
theorem exists_eigenbasis (hH : IsSectionSpace H) {Ω : Set X} (hΩ : MeasurableSet Ω) :
    Antitone (concentrationEigenvalue V H Ω) ∧
      (∀ i, 0 ≤ concentrationEigenvalue V H Ω i ∧ concentrationEigenvalue V H Ω i ≤ 1) ∧
      ∃ b, IsONB V H b ∧ ∀ i j, ip (V.restrict Ω) (b i) (b j) =
        if i = j then (concentrationEigenvalue V H Ω i : ℂ) else 0 := by
  sorry

/-- Formula (28). -/
theorem sum_concentrationEigenvalue (hH : IsSectionSpace H) {Ω : Set X} (hΩ : MeasurableSet Ω) :
    ∑ i, concentrationEigenvalue V H Ω i = ∫ x in Ω, ‖kernel V H x x‖ ∂V := by
  sorry

/-- Formula (29). -/
theorem sum_concentrationEigenvalue_sq (hH : IsSectionSpace H) {Ω : Set X}
    (hΩ : MeasurableSet Ω) :
    ∑ i, concentrationEigenvalue V H Ω i ^ 2 =
      ∫ x in Ω, ∫ y in Ω, ‖kernel V H x y‖ ^ 2 ∂V ∂V := by
  sorry

/-- **Lemma 9**, lower bound (30). -/
theorem le_eigenvalueCount (hH : IsSectionSpace H) {Ω : Set X} (hΩ : MeasurableSet Ω) {γ : ℝ}
    (h0 : 0 < γ) (h1 : γ < 1) :
    ∫ x in Ω, ‖kernel V H x x‖ ∂V -
      1 / (1 - γ) * ∫ x in Ω, ∫ y in Ωᶜ, ‖kernel V H x y‖ ^ 2 ∂V ∂V ≤
        eigenvalueCount V H Ω γ := by
  sorry

/-- **Lemma 9**, upper bound (31). -/
theorem eigenvalueCount_le (hH : IsSectionSpace H) {Ω : Set X} (hΩ : MeasurableSet Ω) {γ : ℝ}
    (h0 : 0 < γ) (h1 : γ < 1) :
    (eigenvalueCount V H Ω γ : ℝ) ≤ ∫ x in Ω, ‖kernel V H x x‖ ∂V +
      1 / γ * ∫ x in Ω, ∫ y in Ωᶜ, ‖kernel V H x y‖ ^ 2 ∂V ∂V := by
  sorry

variable {S : SectionSystem X} {n : ℕ}

/-- **Lemma 10.** -/
theorem eigenvalueCount_le_card (hS : S.IsRegular V n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℕ, 1 ≤ k → ∀ (Λ : Finset X) (A B : ℝ), 0 < B → IsSeparatedAt δ k Λ →
      IsSamplingFor V (S.H k) ((k : ℝ) ^ n) Λ A B → ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
        1 / (1 - γ) ≤ K * max 1 B ∧ ∀ z : X, ∀ r : ℝ, 0 < r →
          (eigenvalueCount V (S.H k) (ball z (r / √k)) γ : ℕ∞) ≤
            ((Λ : Set X) ∩ ball z ((r + δ) / √k)).encard := by
  sorry

/-- **Lemma 11.** -/
theorem card_le_eigenvalueCount (hS : S.IsRegular V n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℕ, 1 ≤ k → ∀ (Λ : Finset X) (C : ℝ), 0 < C → IsSeparatedAt δ k Λ →
      IsInterpolationFor V (S.H k) ((k : ℝ) ^ n) Λ C → ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
        1 / γ ≤ K * max 1 C ∧ ∀ z : X, ∀ r : ℝ, 0 < r →
          ((Λ : Set X) ∩ ball z ((r - δ) / √k)).encard ≤
            (eigenvalueCount V (S.H k) (ball z (r / √k)) γ : ℕ∞) := by
  sorry

/-- **Lemma 7**, inequality (26). -/
theorem landau_sampling (hS : S.IsRegular V n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℕ, 1 ≤ k → ∀ (Λ : Finset X) (A B : ℝ), 0 < B → IsSeparatedAt δ k Λ →
      IsSamplingFor V (S.H k) ((k : ℝ) ^ n) Λ A B → ∀ z : X, ∀ r : ℝ, 0 < r →
        ∫ x in ball z (r / √k), ‖kernel V (S.H k) x x‖ ∂V - K * max 1 B *
          ∫ x in ball z (r / √k), ∫ y in (ball z (r / √k))ᶜ, ‖kernel V (S.H k) x y‖ ^ 2 ∂V ∂V ≤
            ((Λ : Set X) ∩ ball z ((r + δ) / √k)).ncard := by
  sorry

/-- **Lemma 8**, inequality (27). -/
theorem landau_interpolation (hS : S.IsRegular V n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℕ, 1 ≤ k → ∀ (Λ : Finset X) (C : ℝ), 0 < C → IsSeparatedAt δ k Λ →
      IsInterpolationFor V (S.H k) ((k : ℝ) ^ n) Λ C → ∀ z : X, ∀ r : ℝ, 0 < r →
        (((Λ : Set X) ∩ ball z ((r - δ) / √k)).ncard : ℝ) ≤
          ∫ x in ball z (r / √k), ‖kernel V (S.H k) x x‖ ∂V + K * max 1 C *
            ∫ x in ball z (r / √k), ∫ y in (ball z (r / √k))ᶜ,
              ‖kernel V (S.H k) x y‖ ^ 2 ∂V ∂V := by
  sorry

end FM
