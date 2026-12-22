/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Kernel

/-!
# Integrals of the Bergman kernel off the diagonal: Lemmas 12 and 14
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace FM

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure]
  {S : SectionSystem X} {n : ℕ} {β : X → ℝ}

/-- **Lemma 12.** -/
theorem integral_kernel_sq_compl_le (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n))
    (hP : S.IsPositive V n β) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ z : X, ∀ r : ℝ, 0 < r →
      ∫ x in ball z (r / √k), ∫ y in (ball z (r / √k))ᶜ, ‖kernel V (S.H k) x y‖ ^ 2 ∂V ∂V ≤
        C * r ^ (2 * n - 1) := by
  sorry

/-- **Lemma 14 (i).** -/
theorem integral_kernel_le (hV : VolumeBounds V (2 * n)) (hP : S.IsPositive V n β) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ x : X,
      ∫ y, ‖kernel V (S.H k) x y‖ ∂V ≤ C := by
  sorry

/-- **Lemma 14 (ii).** -/
theorem integral_kernel_compl_le (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n))
    (hP : S.IsPositive V n β) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ z : X, ∀ r : ℝ, 0 < r →
      (k : ℝ) ^ n * ∫ x in ball z (r / √k), ∫ y in (ball z (r / √k))ᶜ,
        ‖kernel V (S.H k) x y‖ ∂V ∂V ≤ C * r ^ (2 * n - 1) := by
  sorry

/-- **Lemma 14 (iii).** -/
theorem integral_dist_mul_kernel_le (hV : VolumeBounds V (2 * n)) (hP : S.IsPositive V n β) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ x : X,
      ∫ y, dist x y * ‖kernel V (S.H k) x y‖ ∂V ≤ C / √k := by
  sorry

/-- The number of points of a separated set in a shell (used in the proofs of Lemma 13 and
Theorem 1). -/
theorem encard_shell_le (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n)) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ Λ : Finset X, IsSeparatedAt δ k Λ → ∀ z : X, ∀ r : ℝ,
      1 ≤ r → (((Λ : Set X) ∩ (ball z ((r + δ) / √k) \ ball z ((r - δ) / √k))).ncard : ℝ) ≤
        C * r ^ (2 * n - 1) := by
  sorry

end FM
