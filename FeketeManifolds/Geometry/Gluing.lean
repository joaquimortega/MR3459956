/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Dbar.Local
public import FeketeManifolds.Geometry.Atlas

/-!
# Approximation of smooth sections by holomorphic ones

This is the substitute, on a compact manifold and for a fixed atlas, of the theorem of Hörmander
for line bundles that the paper quotes. A smooth section `g` of a line bundle with curvature `≥ K`
in the charts, `K` large, is at distance `≲ K^{-1/2} ‖∂̄g‖` from a holomorphic section. The
constants depend only on the atlas.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle TauCeti
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Cn n) X]

/-- Smooth sections of a line bundle. -/
def HermitianLineBundle.IsSmoothSection (E : HermitianLineBundle n X) (g : E.ι → X → ℂ) : Prop :=
  (∀ i, ContMDiffOn 𝓘(ℝ, Cn n) 𝓘(ℝ, ℂ) ∞ (g i) (E.U i)) ∧
    ∀ i j, ∀ x ∈ E.U i ∩ E.U j, g i x = E.g i j x * g j x

variable [MeasurableSpace X] {V : Measure X}

namespace GoodAtlas

/-- The energy `‖∂̄g‖²` of a smooth section, computed in the charts of the atlas. -/
def energy (𝒜 : GoodAtlas n X V) (E : HermitianLineBundle n X) (i : Fin 𝒜.N → E.ι)
    (g : E.ι → X → ℂ) : ℝ :=
  ∑ j, ∫ z in ball (𝒜.c j) (3 * 𝒜.ρ), ‖conjWirtingerDeriv (g (i j) ∘ (𝒜.e j).symm) z‖ ^ 2 *
    Real.exp (-E.φ (i j) ((𝒜.e j).symm z))

/-- **The gluing theorem.** -/
theorem exists_section_near [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [BorelSpace X]
    (𝒜 : GoodAtlas n X V) :
    ∃ C K₀ : ℝ, 0 < C ∧ 0 < K₀ ∧ ∀ (E : HermitianLineBundle n X) (i : Fin 𝒜.N → E.ι),
      (∀ j, (𝒜.e j).symm '' closedBall (𝒜.c j) (4 * 𝒜.ρ) ⊆ E.U (i j)) → ∀ K ≥ K₀,
        (∀ j, ∀ z ∈ closedBall (𝒜.c j) (4 * 𝒜.ρ), ∀ v,
          K * ‖v‖ ^ 2 ≤ levi (E.φ (i j) ∘ (𝒜.e j).symm) z v) →
        ∀ g : E.ι → X → ℂ, E.IsSmoothSection g → ∃ s ∈ E.sections,
          ∫ x, ‖E.val (g - s) x‖ ^ 2 ∂V ≤ C / K * 𝒜.energy E i g := by
  sorry

end GoodAtlas

end FM
