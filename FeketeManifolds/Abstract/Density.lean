/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Decay
public import FeketeManifolds.Abstract.Landau

/-!
# Density of sampling and interpolation arrays (Section 6)

Lemma 13, Theorem 3 and Corollary 1. The measure `(i∂∂̄φ)ⁿ` is `ν`, and `β dV = ν / ((2π)ⁿ n!)`.
Lemma 13 needs `r ≥ 1`: as printed, for all `r > 0`, the inequality (39) is false.
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace FM

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure]
  {S : SectionSystem X} {n : ℕ} {β : X → ℝ} {ν : Measure X}

/-- **Lemma 13**, inequality (38). -/
theorem density_sampling (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n)) (hS : S.IsRegular V n)
    (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ (Λ : Finset X) (A B : ℝ), 0 < B →
      IsSeparatedAt δ k Λ → IsSamplingFor V (S.H k) ((k : ℝ) ^ n) Λ A B → ∀ z : X, ∀ r : ℝ,
        1 ≤ r → r / √k ≤ diam (univ : Set X) →
          criticalDensity n - K * max 1 B / r ≤
            ((Λ : Set X) ∩ ball z (r / √k)).ncard / ((k : ℝ) ^ n * ν.real (ball z (r / √k))) := by
  sorry

/-- **Lemma 13**, inequality (39). -/
theorem density_interpolation (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n)) (hS : S.IsRegular V n)
    (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ (Λ : Finset X) (C : ℝ), 0 < C →
      IsSeparatedAt δ k Λ → IsInterpolationFor V (S.H k) ((k : ℝ) ^ n) Λ C → ∀ z : X, ∀ r : ℝ,
        1 ≤ r → r / √k ≤ diam (univ : Set X) →
          ((Λ : Set X) ∩ ball z (r / √k)).ncard / ((k : ℝ) ^ n * ν.real (ball z (r / √k))) ≤
            criticalDensity n + K * max 1 C / r := by
  sorry

/-- **Theorem 3 (i)** for section systems. -/
theorem le_lowerCount (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n)) (hS : S.IsRegular V n)
    (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n))
    {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ) (h : S.IsSamplingArray V n Λ) :
    ∃ M R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀,
      ENNReal.ofReal (criticalDensity n - M / R) ≤ lowerCount n ν Λ R := by
  sorry

/-- **Theorem 3 (ii)** for section systems. -/
theorem upperCount_le (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n)) (hS : S.IsRegular V n)
    (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n))
    {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ) (h : S.IsInterpolationArray V n Λ) :
    ∃ M R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀,
      upperCount n ν Λ R ≤ ENNReal.ofReal (criticalDensity n + M / R) := by
  sorry

omit [CompactSpace X] [BorelSpace X] in
/-- The first step of Corollary 1. -/
theorem le_lowerDensity_of_le_lowerCount {n : ℕ} {ν : Measure X} {Λ : ℕ → Finset X} {M R₀ : ℝ}
    (h : ∀ R ≥ R₀, ENNReal.ofReal (criticalDensity n - M / R) ≤ lowerCount n ν Λ R) :
    ENNReal.ofReal (criticalDensity n) ≤ lowerDensity n ν Λ := by
  sorry

omit [CompactSpace X] [BorelSpace X] in
/-- The second step of Corollary 1. -/
theorem upperDensity_le_of_upperCount_le {n : ℕ} {ν : Measure X} {Λ : ℕ → Finset X} {M R₀ : ℝ}
    (h : ∀ R ≥ R₀, upperCount n ν Λ R ≤ ENNReal.ofReal (criticalDensity n + M / R)) :
    upperDensity n ν Λ ≤ ENNReal.ofReal (criticalDensity n) := by
  sorry

end FM
