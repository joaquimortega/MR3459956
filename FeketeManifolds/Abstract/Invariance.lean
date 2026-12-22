/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Defs

/-!
# Invariance of the density condition under a change of metric (Section 9.1)

The second metric is given by a second metric space `Y` and a bi-Lipschitz bijection `e : X ≃ Y`.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace FM

/-- The invariance of (48) under a change of metric, in the form (49). The function `v` is the
volume of the Euclidean balls, and `ν` and `V` are comparable. -/
theorem density_condition_invariant {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {m : ℕ} (hm : 2 ≤ m) {V ν : Measure X} [IsFiniteMeasure V] [IsFiniteMeasure ν]
    (hV : VolumeBounds V m)
    {ω : ℝ} (hω : 0 < ω) (hball : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      ∀ x, |V.real (ball x r) - ω * r ^ m| ≤ ε * r ^ m)
    {b : ℝ} (hb : 0 < b) (hνV : ∀ s, ν s ≤ ENNReal.ofReal b * V s)
    (hVν : ∀ s, V s ≤ ENNReal.ofReal b * ν s) (e : X ≃ Y) {c : ℝ} (hc : 0 < c)
    (h1 : ∀ x y, dist (e x) (e y) ≤ c * dist x y) (h2 : ∀ x y, dist x y ≤ c * dist (e x) (e y))
    (hshell : ∃ C : ℝ, 0 < C ∧ ∀ y r t, 0 ≤ r → 0 < t →
      (ν.map e).real (ball y (r + t) \ ball y r) ≤ C * t * (r + t) ^ (m - 1))
    {n : ℕ} (hn : m = 2 * n) {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ) {q ε r : ℝ} (hq : 0 < q)
    (hε : 0 < ε) (hr : 0 < r) {k₀ : ℕ} (h : ∀ k ≥ k₀, ∀ x, (q + ε) * ((k : ℝ) ^ n *
      ν.real (ball x (r / √k))) ≤ ((Λ k : Set X) ∩ ball x (r / √k)).ncard) :
    ∃ (R : ℝ) (k₁ : ℕ), 0 < R ∧ ∀ k ≥ k₁, ∀ y, (q + ε / 2) * ((k : ℝ) ^ n *
      (ν.map e).real (ball y (R / √k))) ≤ (e '' (Λ k : Set X) ∩ ball y (R / √k)).ncard := by
  sorry

end FM
