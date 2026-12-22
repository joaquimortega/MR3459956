/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Defs

/-!
# The section system of a line bundle

The values of the sections of `Lᵏ`, in the unit frames of `HermitianLineBundle.val`, form a
`SectionSystem`, and the definitions for line bundles are those for section systems.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Cn n) X]
  [IsManifold 𝓘(ℂ, Cn n) ∞ X]

namespace HermitianLineBundle

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- The scalar product of the values, in the frame of any index. -/
theorem val_mul_conj_val (L : HermitianLineBundle n X) {s t : L.ι → X → ℂ} (hs : s ∈ L.sections)
    (ht : t ∈ L.sections) {i : L.ι} {x : X} (hx : x ∈ L.U i) :
    L.val s x * conj (L.val t x) = s i x * conj (t i x) * Real.exp (-L.φ i x) := by
  sorry

/-- The values of sections, as a linear map. -/
def valₗ (L : HermitianLineBundle n X) : (L.ι → X → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun := L.val
  map_add' s t := by ext x; simp [val, add_mul]
  map_smul' c s := by ext x; simp [val, mul_assoc]

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- A section is determined by its values. -/
theorem injOn_val (L : HermitianLineBundle n X) : InjOn L.val L.sections := by
  sorry

/-- The space of sections is finite dimensional (Section 2.1), and scalar products are
continuous. -/
theorem isSectionSpace (L : HermitianLineBundle n X) :
    IsSectionSpace (L.sections.map L.valₗ) := by
  sorry

/-- The section system of the powers of `L`. -/
def system (L : HermitianLineBundle n X) : SectionSystem X where
  H k := (L.pow k).sections.map (L.pow k).valₗ
  isSectionSpace k := (L.pow k).isSectionSpace
  mul_mem := sorry

variable (L : HermitianLineBundle n X)

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- The two definitions of Fekete configurations agree. -/
theorem isFekete_iff (F : Finset X) : L.IsFekete F ↔ IsFeketeSet (L.sections.map L.valₗ) F := by
  sorry

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- The two definitions of sampling sets agree. -/
theorem isSamplingSet_iff [MeasurableSpace X] (V : Measure X) (k : ℕ) (Λ : Finset X) (A B : ℝ) :
    L.IsSamplingSet V k Λ A B ↔
      IsSamplingFor V ((L.pow k).sections.map (L.pow k).valₗ) ((k : ℝ) ^ n) Λ A B := by
  sorry

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- The two definitions of interpolation sets agree. -/
theorem isInterpolationSet_iff [MeasurableSpace X] (V : Measure X) (k : ℕ) (Λ : Finset X)
    (C : ℝ) : L.IsInterpolationSet V k Λ C ↔
      IsInterpolationFor V ((L.pow k).sections.map (L.pow k).valₗ) ((k : ℝ) ^ n) Λ C := by
  sorry

end HermitianLineBundle

end FM
