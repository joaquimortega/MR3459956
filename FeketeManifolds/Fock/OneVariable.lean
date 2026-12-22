/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Fock.Basic

/-!
# One variable: density conditions in the Bargmann–Fock space

The two consequences of the theorems of Seip and Wallstén that Section 9 needs. The critical density
is one point per area `π`: a ball of radius `r` contains `r²` points.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology ComplexConjugate

namespace FM

variable {n : ℕ}

/-- A set with more than `(1 + c) r²` points in the discs of a fixed radius `r` is a uniqueness set
for `BF^∞`. -/
theorem eq_zero_of_dense {Γ : Set (Cn 1)} {δ r c : ℝ} (hδ : 0 < δ) (hs : IsSep δ Γ) (hr : 0 < r)
    (hc : 0 < c) (hd : ∀ z, ENNReal.ofReal ((1 + c) * r ^ 2) ≤ (Γ ∩ closedBall z r).encard)
    {f : Cn 1 → ℂ} (hf : Differentiable ℂ f) {C : ℝ}
    (hC : ∀ z, ‖f z‖ ≤ C * Real.exp (‖z‖ ^ 2 / 2)) (h0 : ∀ σ ∈ Γ, f σ = 0) : f = 0 := by
  sorry

/-- A separated set with less than `(1 - c) r²` points in the discs of a fixed radius `r` has
interpolating functions, with a constant that depends only on `δ`, `r`, `c`. -/
theorem exists_lagrange_of_sparse {δ r c : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ Γ : Set (Cn 1), Γ.Finite → IsSep δ Γ →
      (∀ z, ((Γ ∩ ball z r).encard : ℝ≥0∞) ≤ ENNReal.ofReal ((1 - c) * r ^ 2)) → ∀ σ ∈ Γ,
        ∃ f : Cn 1 → ℂ, Differentiable ℂ f ∧ f σ = Real.exp (‖σ‖ ^ 2 / 2) ∧
          (∀ τ ∈ Γ, τ ≠ σ → f τ = 0) ∧ fockSq f ≤ ENNReal.ofReal C := by
  sorry

end FM
