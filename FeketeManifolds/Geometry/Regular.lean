/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Atlas
public import FeketeManifolds.Geometry.Sections

/-!
# The estimates that hold for all line bundles: (10) and Lemma 4
-/

public section

open MeasureTheory Metric Set Filter Module Bundle
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

/-- The sub-mean value property (10) for a function that is holomorphic near one point. -/
theorem norm_rpow_le_of_holomorphic (n : ℕ) (B r p : ℝ) (hr : 0 < r) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : Cn n → ℝ) (a : Cn n), ContDiffOn ℝ ∞ φ (ball a r) →
      (∀ z ∈ ball a r, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ B) → ∀ k : ℕ, 1 ≤ k → ∀ f : Cn n → ℂ,
        DifferentiableOn ℂ f (ball a r) → ∀ t : ℝ, 0 < t → t ≤ r / (2 * √k) →
          (‖f a‖ * Real.exp (-k * φ a / 2)) ^ p ≤
            C / t ^ (2 * n) * ∫ z in ball a t, (‖f z‖ * Real.exp (-k * φ z / 2)) ^ p := by
  sorry

/-- **Lemma 4** in the form that is used: a holomorphic function with `|f|² e^{-kφ} ≤ M²` near `z`
has `|f| e^{-kφ/2}` with Lipschitz constant `≤ C √k M`. The constant depends on bounds of the first
two derivatives of `φ`. -/
theorem abs_norm_sub_le_of_holomorphic (n : ℕ) (B r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : Cn n → ℝ) (a : Cn n), ContDiffOn ℝ ∞ φ (ball a r) →
      (∀ z ∈ ball a r, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ B) → ∀ k : ℕ, 1 ≤ k → ∀ f : Cn n → ℂ,
        DifferentiableOn ℂ f (ball a r) → ∀ M : ℝ,
          (∀ z ∈ ball a r, ‖f z‖ * Real.exp (-k * φ z / 2) ≤ M) → ∀ z ∈ ball a (r / (2 * √k)),
            |‖f z‖ * Real.exp (-k * φ z / 2) - ‖f a‖ * Real.exp (-k * φ a / 2)| ≤
              C * √k * M * dist z a := by
  sorry

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Cn n) X]
  [IsManifold 𝓘(ℂ, Cn n) ∞ X]
  [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] {V : Measure X}

/-- The sub-mean value property (10) and the Lipschitz estimate for the powers of `L`. -/
theorem HermitianLineBundle.isRegular (hV : IsVolume n V)
    (L : HermitianLineBundle n X) : L.system.IsRegular V n := by
  sorry

end FM
