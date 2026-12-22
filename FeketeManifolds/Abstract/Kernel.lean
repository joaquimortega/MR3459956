/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Defs

/-!
# The Bergman kernel (Section 2.2) and Lemma 2
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace FM

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure] {H : Submodule ℂ (X → ℂ)}

theorem IsSectionSpace.continuous_norm (hH : IsSectionSpace H) {s : X → ℂ} (hs : s ∈ H) :
    Continuous fun x ↦ ‖s x‖ := by
  sorry

theorem exists_isONB (hH : IsSectionSpace H) : ∃ b, IsONB V H b := by
  sorry

/-- The kernel does not depend on the orthonormal basis. -/
theorem kernel_eq_sum (hH : IsSectionSpace H) {b : Basis (Fin (finrank ℂ H)) ℂ H}
    (hb : IsONB V H b) (x y : X) :
    kernel V H x y = ∑ j, (b j : X → ℂ) x * conj ((b j : X → ℂ) y) := by
  sorry

/-- Formula (5). -/
theorem conj_kernel (x y : X) : conj (kernel V H x y) = kernel V H y x := by
  sorry

/-- **Lemma 1.** The function `x ↦ Π(x, y)` is a section `Φ_y`. -/
theorem kernel_mem (y : X) : (fun x ↦ kernel V H x y) ∈ H := by
  sorry

/-- The reproducing formula. -/
theorem reproducing (hH : IsSectionSpace H) {s : X → ℂ} (hs : s ∈ H) (x : X) :
    ∫ y, s y * kernel V H x y ∂V = s x := by
  sorry

/-- Formula (6): the Bergman function is `∑ |sⱼ|²`, in particular it is real and nonnegative. -/
theorem kernel_self (hH : IsSectionSpace H) (x : X) :
    kernel V H x x = (‖kernel V H x x‖ : ℂ) := by
  sorry

/-- Formula (7). -/
theorem integral_norm_kernel_sq (hH : IsSectionSpace H) (x : X) :
    ∫ y, ‖kernel V H x y‖ ^ 2 ∂V = ‖kernel V H x x‖ := by
  sorry

theorem continuous_norm_kernel (hH : IsSectionSpace H) :
    Continuous fun p : X × X ↦ ‖kernel V H p.1 p.2‖ := by
  sorry

/-- The dimension is the integral of the Bergman function. -/
theorem integral_norm_kernel_self (hH : IsSectionSpace H) :
    ∫ x, ‖kernel V H x x‖ ∂V = finrank ℂ H := by
  sorry

/-- `|s(x)|² ≤ Π(x, x) ‖s‖²`. -/
theorem norm_sq_le_kernel (hH : IsSectionSpace H) {s : X → ℂ} (hs : s ∈ H) (x : X) :
    ‖s x‖ ^ 2 ≤ ‖kernel V H x x‖ * ∫ y, ‖s y‖ ^ 2 ∂V := by
  sorry

/-- **Lemma 2** (Plancherel–Pólya). -/
theorem SectionSystem.IsRegular.sum_le {S : SectionSystem X} {n : ℕ} (hS : S.IsRegular V n) {p : ℝ}
    (hp : 1 ≤ p) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ Λ : Finset X,
      IsSeparatedAt δ k Λ → ∀ s ∈ S.H k,
        ∑ x ∈ Λ, ‖s x‖ ^ p ≤ C * (k : ℝ) ^ n / δ ^ (2 * n) * ∫ x, ‖s x‖ ^ p ∂V := by
  sorry

end FM
