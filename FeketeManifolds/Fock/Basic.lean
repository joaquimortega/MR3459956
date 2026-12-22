/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Fock.Defs

/-!
# Basic estimates in the Bargmann–Fock space, and weak limits of separated sets
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology ComplexConjugate

namespace FM

variable {n : ℕ}

/-- The sub-mean value property for the weight `e^{-|z|²}`. -/
theorem exists_norm_sq_le_setLIntegral {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Cn n → ℂ) (a : Cn n), DifferentiableOn ℂ f (ball a r) →
      ENNReal.ofReal (‖f a‖ ^ 2 * Real.exp (-‖a‖ ^ 2)) ≤ ENNReal.ofReal C *
        ∫⁻ z in ball a r, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) := by
  sorry

/-- Plancherel–Pólya inequality on a set: the balls of radius `δ / 2` are disjoint. -/
theorem exists_fockSum_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Cn n → ℂ) (Γ U : Set (Cn n)), IsSep δ Γ → IsOpen U →
      DifferentiableOn ℂ f U → (∀ a ∈ Γ, ball a (δ / 2) ⊆ U) → fockSum Γ f ≤ ENNReal.ofReal C *
        ∫⁻ z in U, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) := by
  sorry

/-- The reproducing kernel of `BF²` is `π⁻ⁿ e^{⟨z, w⟩}`. The inner product of Mathlib is conjugate
linear in the first variable. -/
theorem fock_reproducing {f : Cn n → ℂ} (hf : Differentiable ℂ f) (hf2 : fockSq f ≠ ⊤) (z : Cn n) :
    ∫ w, f w * Complex.exp (inner ℂ w z) * Real.exp (-‖w‖ ^ 2) = (Real.pi : ℂ) ^ n * f z := by
  sorry

/-- An interpolation sequence for `BF²` is separated. -/
theorem IsFockInterpolation.exists_isSep {Γ : Set (Cn n)} (h : IsFockInterpolation Γ) :
    ∃ δ : ℝ, 0 < δ ∧ IsSep δ Γ := by
  sorry

/-- Uniformly separated sets have weak limits along ultrafilters. -/
theorem exists_tendstoWeakly {ι : Type*} (l : Ultrafilter ι) {δ : ℝ} (hδ : 0 < δ)
    {Γ : ι → Set (Cn n)} (hΓ : ∀ᶠ i in l, IsSep δ (Γ i)) :
    ∃ Γ₀, IsSep δ Γ₀ ∧ TendstoWeakly Γ (l : Filter ι) Γ₀ := by
  sorry

/-- Points of a weak limit are limits of points. -/
theorem TendstoWeakly.eventually_exists {ι : Type*} {l : Filter ι} {δ : ℝ} (hδ : 0 < δ)
    {Γ : ι → Set (Cn n)} {Γ₀ : Set (Cn n)} (hΓ : ∀ᶠ i in l, IsSep δ (Γ i)) (h0 : IsSep δ Γ₀)
    (h : TendstoWeakly Γ l Γ₀) {σ : Cn n} (hσ : σ ∈ Γ₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ a ∈ Γ i, dist a σ < ε := by
  sorry

/-- In a bounded set, all the points of `Γ i` are close to points of the weak limit. -/
theorem TendstoWeakly.eventually_forall {ι : Type*} {l : Filter ι} {δ : ℝ} (hδ : 0 < δ)
    {Γ : ι → Set (Cn n)} {Γ₀ : Set (Cn n)} (hΓ : ∀ᶠ i in l, IsSep δ (Γ i)) (h0 : IsSep δ Γ₀)
    (h : TendstoWeakly Γ l Γ₀) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ a ∈ Γ i, ‖a‖ ≤ M → ∃ σ ∈ Γ₀, dist a σ < ε := by
  sorry

/-- Normal families: locally bounded holomorphic functions on balls that exhaust `ℂⁿ` have limits
along ultrafilters, locally uniformly. -/
theorem exists_tendsto_of_locally_bounded {ι : Type*} (l : Ultrafilter ι) {R : ι → ℝ}
    (hR : Tendsto R l atTop) {f : ι → Cn n → ℂ}
    (hf : ∀ᶠ i in l, DifferentiableOn ℂ (f i) (ball 0 (R i)))
    (hb : ∀ M : ℝ, ∃ C : ℝ, ∀ᶠ i in l, ∀ z, ‖z‖ ≤ M → ‖f i z‖ ≤ C) :
    ∃ g : Cn n → ℂ, Differentiable ℂ g ∧
      ∀ M : ℝ, TendstoUniformlyOn f g l (closedBall 0 M) := by
  sorry

end FM
