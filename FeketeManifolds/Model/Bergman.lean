/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Kernel
public import FeketeManifolds.Fock.Basic
public import FeketeManifolds.Model.Limits

/-!
# The Bergman function and the Bergman kernel in normal coordinates

Formula (34), with the error `O(k^{n - 1/2})`, from the existence of peak sections; the lower and
upper bounds (8); and the convergence of the kernel to the kernel of the Bargmann–Fock space
([BSZ00], quoted on pp. 452 and 462).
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

/-- Formula (34): here `D x = (π ⁿ β x)⁻¹`. -/
theorem abs_kernel_sub_le (𝓜 : LocalModel S V n univ) (hM : 𝓜.HasPeak) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ x,
      |‖kernel V (S.H k) x x‖ - 1 / (Real.pi ^ n * 𝓜.D x) * (k : ℝ) ^ n| ≤
        C * (k : ℝ) ^ n / √k := by
  sorry

/-- The properties (8), (9), (34) from the local model and the decay of the kernel. -/
theorem isPositive (𝓜 : LocalModel S V n univ) (hM : 𝓜.HasPeak)
    (hd : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ x y,
      ‖kernel V (S.H k) x y‖ ≤ C * (k : ℝ) ^ n * Real.exp (-c * √k * dist x y)) :
    S.IsPositive V n fun x ↦ 1 / (Real.pi ^ n * 𝓜.D x) := by
  sorry

/-- Universality of the Bergman kernel. -/
theorem kernel_universality (𝓜 : LocalModel S V n univ) (hM : 𝓜.HasPeak) (M : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ x, ∀ w w' : Cn n, ‖w‖ ≤ M → ‖w'‖ ≤ M →
      ‖(Real.pi ^ n * 𝓜.D x / (k : ℝ) ^ n : ℝ) * (𝓜.fr x k w *
        kernel V (S.H k) (𝓜.T x k w) (𝓜.T x k w') * conj (𝓜.fr x k w')) -
          Complex.exp (inner ℂ w' w)‖ ≤ ε := by
  sorry

end LocalModel

end FM
