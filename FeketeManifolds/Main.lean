/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Invariance
public import FeketeManifolds.Abstract.Wasserstein
public import FeketeManifolds.Geometry.Big
public import FeketeManifolds.Geometry.Isotropic
public import FeketeManifolds.Model.OneDim
public import FeketeManifolds.Model.Simultaneous
public import FeketeManifolds.Model.Strict

/-!
# The main theorems

`X` is a compact complex manifold of dimension `n ≥ 1`, with a smooth Riemannian metric, its
Riemannian distance and its volume `V`. It is connected because the distance is finite. The paper
takes a hermitian metric; only the theorems of dimension one use that the metric is hermitian. The
real manifold structure is a consequence of the complex one, but Lean needs both instances to speak
about Riemannian metrics.
-/

public section

open MeasureTheory Metric Set Filter Module Bundle
open scoped ContDiff ENNReal Topology Manifold

namespace FM

namespace Main

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [ChartedSpace (Cn n) X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X]
  {V ν : Measure X} {L : HermitianLineBundle n X}

/-- **Theorem 1** (p. 426). The ball has radius `r ≥ 1 / √k`: for a fixed `r > 0` this holds for all
large `k`. The constant depends neither on `r` nor on `x`. -/
theorem theorem1 (hn : 1 ≤ n) (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) :
    ∃ (C : ℝ) (k₀ : ℕ), ∀ k ≥ k₀, ∀ F : Finset X, (L.pow k).IsFekete F → ∀ x : X, ∀ r : ℝ,
      1 / √k ≤ r → |(((F : Set X) ∩ ball x r).ncard : ℝ) / F.card -
        ν.real (ball x r) / ν.real univ| ≤ C / (r * √k) * (ν.real (ball x r) / ν.real univ) := by
  sorry

/-- **Theorem 2** (p. 426). -/
theorem theorem2 (hn : 1 ≤ n) (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) :
    ∃ (c C : ℝ) (k₀ : ℕ), 0 < c ∧ ∀ k ≥ k₀, ∀ F : Finset X, (L.pow k).IsFekete F →
      ENNReal.ofReal (c / √k) ≤ wasserstein (pointMeasure F) ((ν univ)⁻¹ • ν) ∧
        wasserstein (pointMeasure F) ((ν univ)⁻¹ • ν) ≤ ENNReal.ofReal (C / √k) := by
  sorry

/-- The remark after Theorem 2: the lower bound holds for all sets with the cardinality of the
Fekete points. -/
theorem theorem2_lower (hn : 1 ≤ n) (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) :
    ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧ ∀ k ≥ k₀, ∀ F : Finset X,
      F.card = finrank ℂ (L.pow k).sections →
        ENNReal.ofReal (c / √k) ≤ wasserstein (pointMeasure F) ((ν univ)⁻¹ • ν) := by
  sorry

/-- **Theorem 3 (i)** (p. 428). -/
theorem theorem3_sampling (hn : 1 ≤ n) (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ)
    (h : L.IsSamplingArray V Λ) :
    ∃ M R₀ : ℝ, ∀ R ≥ R₀, ENNReal.ofReal (criticalDensity n - M / R) ≤ lowerCount n ν Λ R := by
  sorry

/-- **Theorem 3 (ii)** (p. 428). -/
theorem theorem3_interpolation (hn : 1 ≤ n) (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ)
    (h : L.IsInterpolationArray V Λ) :
    ∃ M R₀ : ℝ, ∀ R ≥ R₀, upperCount n ν Λ R ≤ ENNReal.ofReal (criticalDensity n + M / R) := by
  sorry

/-- **Corollary 1** (p. 428), sampling arrays, with the strict inequality that the paper proves only
in dimension one. -/
theorem corollary1_sampling (hn : 1 ≤ n) (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ)
    (h : L.IsSamplingArray V Λ) :
    ENNReal.ofReal (criticalDensity n) < lowerDensity n ν Λ := by
  sorry

/-- **Corollary 1** (p. 428), interpolation arrays, with the strict inequality that the paper proves
only in dimension one. -/
theorem corollary1_interpolation (hn : 1 ≤ n) (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ)
    (h : L.IsInterpolationArray V Λ) :
    upperDensity n ν Λ < ENNReal.ofReal (criticalDensity n) := by
  sorry

/-- **Corollary 2** (p. 435). -/
theorem corollary2 (hn : 1 ≤ n) (hV : IsVolume n V) (hL : L.IsPositive) {F : ℕ → Finset X}
    (hF : ∀ k, (L.pow k).IsFekete (F k)) {ε : ℝ} (hε : 0 < ε) :
    L.IsSamplingArray V (fun k ↦ F ⌊(1 + ε) * k⌋₊) ∧
      (ε < 1 → L.IsInterpolationArray V fun k ↦ F ⌊(1 - ε) * k⌋₊) := by
  sorry

/-- **Corollary 3** (p. 448). -/
theorem corollary3 (hn : 1 ≤ n) (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) {ε : ℝ} (hε : 0 < ε) :
    (∃ Λ : ℕ → Finset X, IsSeparatedArray Λ ∧ L.IsSamplingArray V Λ ∧
      upperDensity n ν Λ < ENNReal.ofReal (criticalDensity n + ε)) ∧
    ∃ Λ : ℕ → Finset X, IsSeparatedArray Λ ∧ L.IsInterpolationArray V Λ ∧
      ENNReal.ofReal (criticalDensity n - ε) < lowerDensity n ν Λ := by
  sorry

/-- **Theorem 5** (p. 429). The manifold is projective: this is expressed by the existence of a
positive line bundle `A` (Kodaira). -/
theorem theorem5 (hn : 1 ≤ n) (hV : IsVolume n V) {A : HermitianLineBundle n X}
    (hA : A.IsPositive) (hL : L.IsSemipositive) {x₀ : X} (hx : L.IsPositiveAt x₀)
    (Λ : ℕ → Finset X) : ¬(L.IsSamplingArray V Λ ∧ L.IsInterpolationArray V Λ) := by
  sorry

end Main

namespace Main

variable {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [ChartedSpace (Cn 1) X] [IsManifold 𝓘(ℂ, Cn 1) ∞ X] [IsManifold 𝓘(ℝ, Cn 1) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn 1) ∞ (Cn 1) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn 1) X] [MeasurableSpace X] [BorelSpace X]
  {V ν : Measure X} {L : HermitianLineBundle 1 X}

/-- **Theorem 8** (p. 456): sampling arrays and the condition (47). The densities are with respect
to `k (i∂∂̄φ)`, and the critical value is `1 / (2π)`. -/
theorem theorem8 (hV : IsVolume 1 V) (hH : IsHermitianMetric 1 X) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ) :
    L.IsSamplingArray V Λ ↔ ∃ (ε r : ℝ) (k₀ : ℕ), 0 < ε ∧ 0 < r ∧ ∀ k ≥ k₀, ∀ x,
      criticalDensity 1 + ε <
        ((Λ k : Set X) ∩ ball x (r / √k)).ncard / (k * ν.real (ball x (r / √k))) := by
  sorry

/-- **Theorem 9** (p. 459): interpolation arrays and the condition (52). -/
theorem theorem9 (hV : IsVolume 1 V) (hH : IsHermitianMetric 1 X) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ) :
    L.IsInterpolationArray V Λ ↔ ∃ (ε r : ℝ) (k₀ : ℕ), 0 < ε ∧ 0 < r ∧ ∀ k ≥ k₀, ∀ x,
      ((Λ k : Set X) ∩ ball x (r / √k)).ncard / (k * ν.real (ball x (r / √k))) <
        criticalDensity 1 - ε := by
  sorry

/-- **Theorem 4** (p. 428), sampling arrays. -/
theorem theorem4_sampling (hV : IsVolume 1 V) (hH : IsHermitianMetric 1 X) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ) :
    L.IsSamplingArray V Λ ↔ ENNReal.ofReal (criticalDensity 1) < lowerDensity 1 ν Λ := by
  sorry

/-- **Theorem 4** (p. 428), interpolation arrays. -/
theorem theorem4_interpolation (hV : IsVolume 1 V) (hH : IsHermitianMetric 1 X)
    (hL : L.IsPositive) (hν : L.IsCurvatureMeasure ν) {Λ : ℕ → Finset X}
    (hΛ : IsSeparatedArray Λ) :
    L.IsInterpolationArray V Λ ↔ upperDensity 1 ν Λ < ENNReal.ofReal (criticalDensity 1) := by
  sorry

end Main

end FM
