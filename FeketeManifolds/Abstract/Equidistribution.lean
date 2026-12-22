/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Decay
public import FeketeManifolds.Abstract.Fekete

/-!
# Equidistribution of Fekete points (Sections 7.1 and 7.2)

Lemma 15, Theorem 1, Lemma 5 and Corollary 3 for section systems.
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace FM

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure]
  {H : Submodule ℂ (X → ℂ)} {S : SectionSystem X} {n : ℕ} {β : X → ℝ} {ν : Measure X}

/-- **Lemma 15.** With `Φ_a = Π(·, a)`, which satisfies (iii) by definition, `(i)` the integral of
`⟨ℓ_a, Φ_a⟩` is `1` and `(ii)` the sum of `⟨ℓ_a(x), Φ_a(x)⟩` is `Π(x, x)`. -/
theorem lagrange_dual (hH : IsSectionSpace H) {F : Finset X} {l : X → X → ℂ}
    (hl : ∀ a ∈ F, l a ∈ H) (h1 : ∀ a ∈ F, l a a = 1)
    (hexp : ∀ s ∈ H, ∀ x, s x = ∑ a ∈ F, s a * l a x) :
    (∀ a ∈ F, ip V (l a) (fun x ↦ kernel V H x a) = 1) ∧
      ∀ x, ∑ a ∈ F, l a x * conj (kernel V H x a) = kernel V H x x := by
  sorry

/-- Formula (40). -/
theorem abs_card_fekete_sub_le (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n)) (hS : S.IsRegular V n)
    (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n)) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ F, IsFeketeSet (S.H k) F → ∀ z : X, ∀ r : ℝ,
      1 ≤ r → r / √k ≤ diam (univ : Set X) →
        |(((F : Set X) ∩ ball z (r / √k)).ncard : ℝ) -
          criticalDensity n * (k : ℝ) ^ n * ν.real (ball z (r / √k))| ≤ C * r ^ (2 * n - 1) := by
  sorry

/-- Formula (41), with the error `O(k^{-1/2})`. -/
theorem abs_finrank_sub_le (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n)) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀,
      |(finrank ℂ (S.H k) : ℝ) - criticalDensity n * (k : ℝ) ^ n * ν.real univ| ≤
        C * (k : ℝ) ^ n / √k := by
  sorry

/-- **Theorem 1** for section systems. The condition `1 / √k ≤ r` is implicit in the paper: it
holds for `k` large if `r` is fixed. -/
theorem fekete_equidistribution [Nonempty X] (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n))
    (hS : S.IsRegular V n) (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n)) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ F, IsFeketeSet (S.H k) F → ∀ x : X, ∀ r : ℝ,
      1 / √k ≤ r → |(((F : Set X) ∩ ball x r).ncard : ℝ) / F.card -
        ν.real (ball x r) / ν.real univ| ≤ C / (r * √k) * (ν.real (ball x r) / ν.real univ) := by
  sorry

/-- **Lemma 5** for section systems. -/
theorem exists_fekete_mem_ball (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n)) (hS : S.IsRegular V n)
    (hP : S.IsPositive V n β) :
    ∃ R : ℝ, 0 < R ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ F, IsFeketeSet (S.H k) F → ∀ x : X,
      ∃ a ∈ F, dist a x < R / √k := by
  sorry

/-- The density of the perturbed array `F_{ρ k}` (Section 7.2) is `ρⁿ` times the critical one. -/
theorem density_fekete [Nonempty X] (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n))
    (hS : S.IsRegular V n) (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n)) {ρ : ℝ} (hρ : 0 < ρ)
    {F : ℕ → Finset X} (hF : ∀ k, IsFeketeSet (S.H k) (F k)) :
    lowerDensity n ν (fun k ↦ F ⌊ρ * k⌋₊) = ENNReal.ofReal (ρ ^ n * criticalDensity n) ∧
      upperDensity n ν (fun k ↦ F ⌊ρ * k⌋₊) = ENNReal.ofReal (ρ ^ n * criticalDensity n) := by
  sorry

/-- **Corollary 2** for section systems. -/
theorem fekete_arrays (hS : S.IsRegular V n) (hP : S.IsPositive V n β) {F : ℕ → Finset X}
    (hF : ∀ k, IsFeketeSet (S.H k) (F k)) {ε : ℝ} (hε : 0 < ε) :
    S.IsSamplingArray V n (fun k ↦ F ⌊(1 + ε) * k⌋₊) ∧
      (ε < 1 → S.IsInterpolationArray V n fun k ↦ F ⌊(1 - ε) * k⌋₊) := by
  sorry

end FM
