/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Defs
public import FockHypersurfaces.Hormander

/-!
# Local approximation of smooth functions by holomorphic functions

Hörmander's theorem on `ℂⁿ` gives a local statement: on a ball a smooth function `g` differs from a
holomorphic one by at most `K^{-1/2} ‖∂̄g‖`, in the weighted `L²` norms, if the weight has Levi form
`≥ K` on a larger ball. The constant is the one of Hörmander's theorem: it does not depend on the
weight.
-/

public section

open MeasureTheory Metric Set Filter TauCeti
open scoped ContDiff Topology

namespace FM

variable {n : ℕ}

/-- The two definitions of the Levi form agree. -/
theorem levi_eq (u : Cn n → ℝ) (z v : Cn n) : levi u z v = FH.levi u z v := by
  sorry

/-- The local step: `2ρ`, `3ρ` and `4ρ` are the radii of the solution, of the energy and of the
domain of the weight. -/
theorem exists_holomorphic_near {c : Cn n} {ρ K ε : ℝ} (hρ : 0 < ρ) (hK : 0 < K) (hε : 0 < ε)
    {ψ : Cn n → ℝ} {W : Set (Cn n)} (hW : IsOpen W) (hWc : closedBall c (4 * ρ) ⊆ W)
    (hψ : ContDiffOn ℝ ∞ ψ W) (hL : ∀ z ∈ closedBall c (4 * ρ), ∀ v, K * ‖v‖ ^ 2 ≤ levi ψ z v)
    {g : Cn n → ℂ} (hg : ContDiffOn ℝ ∞ g W) :
    ∃ h : Cn n → ℂ, DifferentiableOn ℂ h (ball c (2 * ρ)) ∧
      ∫ z in ball c (2 * ρ), ‖g z - h z‖ ^ 2 * Real.exp (-ψ z) ≤
        K⁻¹ * (∫ z in ball c (3 * ρ), ‖conjWirtingerDeriv g z‖ ^ 2 * Real.exp (-ψ z) + ε) := by
  sorry

end FM
