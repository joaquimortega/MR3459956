/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Fock.Uniqueness
public import FeketeManifolds.Abstract.Levels
public import FeketeManifolds.Model.Limits

/-!
# No arrays are simultaneously sampling and interpolation (Theorem 5), for section systems
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace FM

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure] {S : SectionSystem X} {n : ℕ}
  {β : X → ℝ}
  {P : Set X}

/-- **Theorem 5** for section systems with normal coordinates and approximation at one point. -/
theorem LocalModel.not_sampling_and_interpolation (𝓜 : LocalModel S V n P) (hP : P.Nonempty)
    (hn : 1 ≤ n) (hS : S.IsRegular V n) (hM : 𝓜.HasApprox) (Λ : ℕ → Finset X) :
    ¬(S.IsSamplingArray V n Λ ∧ S.IsInterpolationArray V n Λ) := by
  sorry

end FM
