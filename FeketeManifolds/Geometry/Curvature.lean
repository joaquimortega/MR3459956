/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Atlas

/-!
# Curvature (Sections 2.1 and 6.1)

The Levi form and the complex Hessian under holomorphic changes of coordinates, positivity of the
curvature in all the charts, and the measure `(i∂∂̄φ)ⁿ`.
-/

public section

open MeasureTheory Metric Set Filter Module Bundle
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

/-- The Levi form under a holomorphic change of variables. -/
theorem levi_comp_holomorphic {n : ℕ} {u : Cn n → ℝ} {F : Cn n → Cn n} {z : Cn n}
    (hu : ContDiffAt ℝ 2 u (F z)) (hF : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ F w) (v : Cn n) :
    levi (u ∘ F) z v = levi u (F z) (fderiv ℂ F z v) := by
  sorry

/-- The logarithm of the modulus of a holomorphic function is pluriharmonic. -/
theorem levi_log_norm_sq {n : ℕ} {g : Cn n → ℂ} {z : Cn n}
    (hg : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w) (h0 : g z ≠ 0) (v : Cn n) :
    levi (fun w ↦ Real.log (‖g w‖ ^ 2)) z v = 0 := by
  sorry

/-- The complex Hessian is the matrix of the Levi form. -/
theorem levi_eq_dotProduct {n : ℕ} {u : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z)
    (v : Cn n) :
    (levi u z v : ℂ) = ∑ j, ∑ k, complexHessian u z j k * v j * conj (v k) := by
  sorry

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Cn n) X]
  [IsManifold 𝓘(ℂ, Cn n) ∞ X]
  [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] {V : Measure X}

/-- The curvature is positive in all the charts of the atlas and all the frames. -/
theorem HermitianLineBundle.IsPositiveAt.levi_pos {L : HermitianLineBundle n X} {x : X}
    (h : L.IsPositiveAt x) {e : OpenPartialHomeomorph X (Cn n)} (he : e ∈ atlas (Cn n) X)
    (hx : x ∈ e.source) {i : L.ι} (hi : x ∈ L.U i) {v : Cn n} (hv : v ≠ 0) :
    0 < levi (L.φ i ∘ e.symm) (e x) v := by
  sorry

/-- A semipositive metric has a nonnegative Levi form in all the charts. -/
theorem HermitianLineBundle.IsSemipositive.levi_nonneg {L : HermitianLineBundle n X}
    (h : L.IsSemipositive) {e : OpenPartialHomeomorph X (Cn n)} (he : e ∈ atlas (Cn n) X) {x : X}
    (hx : x ∈ e.source) {i : L.ι} (hi : x ∈ L.U i) (v : Cn n) :
    0 ≤ levi (L.φ i ∘ e.symm) (e x) v := by
  sorry

/-- The measure `(i∂∂̄φ)ⁿ` exists and is unique. (If the metric is not semipositive, the definition
takes the positive part of the density.) -/
theorem HermitianLineBundle.existsUnique_isCurvatureMeasure (L : HermitianLineBundle n X) :
    ∃! ν : Measure X, L.IsCurvatureMeasure ν := by
  sorry

/-- Formula (33): the density of `(i∂∂̄φ)ⁿ` with respect to the volume. It is enough to know it at
each point in one chart; `D x` is `1 / (λ₁(x) ⋯ λₙ(x))`. -/
theorem HermitianLineBundle.IsCurvatureMeasure.eq_withDensity {L : HermitianLineBundle n X}
    (hL : L.IsPositive) (hV : IsVolume n V) {ν : Measure X} (hν : L.IsCurvatureMeasure ν)
    {D : X → ℝ} (hD : ∀ x, ∃ i, x ∈ L.U i ∧ D x * (complexHessian (L.φ i ∘ (chartAt (Cn n) x).symm)
      (chartAt (Cn n) x x)).det.re = √(gram n x (chartAt (Cn n) x x)).det) :
    ν = V.withDensity fun x ↦ ENNReal.ofReal (1 / (Real.pi ^ n * D x) / criticalDensity n) := by
  sorry

end FM
