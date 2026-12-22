/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Fock.Basic

/-!
# Uniqueness in the Bargmann–Fock space

A sampling sequence for `BF²(ℂⁿ)` is a uniqueness set for the entire functions of polynomial growth
with respect to `e^{|z|²/2}`, and there is a dual statement for interpolation sequences. As a
consequence there are no sequences that are both sampling and interpolation in `BF²(ℂⁿ)`, the result
of Ascensi, Feichtinger and Kaiblinger and of Gröchenig and Malinnikova that is quoted on p. 452.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology ComplexConjugate

namespace FM

variable {n : ℕ}

/-- A sampling sequence is a uniqueness set for functions of polynomial growth. -/
theorem IsFockSampling.eq_zero {Γ : Set (Cn n)} (hΓ : IsFockSampling Γ) {δ : ℝ} (hδ : 0 < δ)
    (hs : IsSep δ Γ) {f : Cn n → ℂ} (hf : Differentiable ℂ f) {C : ℝ} {N : ℕ}
    (hC : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ N * Real.exp (‖z‖ ^ 2 / 2)) (h0 : ∀ σ ∈ Γ, f σ = 0) :
    f = 0 := by
  sorry

/-- The dual statement: the normalized kernels at the points of an interpolation sequence are
linearly independent for bounded coefficients. -/
theorem IsFockInterpolation.eq_zero {Γ : Set (Cn n)} (hΓ : IsFockInterpolation Γ) {a : Cn n → ℂ}
    {C : ℝ} (hC : ∀ σ ∈ Γ, ‖a σ‖ ≤ C)
    (h0 : ∀ z, ∑' σ : Γ, a σ * Complex.exp (inner ℂ (σ : Cn n) z) *
      Real.exp (-‖(σ : Cn n)‖ ^ 2 / 2) = 0) :
    ∀ σ ∈ Γ, a σ = 0 := by
  sorry

/-- There are no sequences that are simultaneously sampling and interpolation for `BF²(ℂⁿ)`. -/
theorem not_isFockSampling_and_isFockInterpolation (hn : 1 ≤ n) (Γ : Set (Cn n)) :
    ¬(IsFockSampling Γ ∧ IsFockInterpolation Γ) := by
  sorry

end FM
