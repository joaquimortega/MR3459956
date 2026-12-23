/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Positive
import FeketeManifolds.Geometry.Big.LocalApprox

/-!
# Semipositive line bundles with a point of positive curvature

If `X` has a positive line bundle `A` (that is, `X` is projective) and `L` is semipositive and
positive at a point, then `L` is big: some `Lᴺ ⊗ A⁻¹` has a nonzero section. The paper quotes this
from Siu ([Siu84], [MM07, Theorem 2.3.30]). It replaces the singular metric `φ_s` of the paper, and
gives Lemma 16 for `L`.

## Implementation notes

The theorem quoted from Siu is proved here by an elementary Siegel lemma argument, in the files of
`Big/`.

* The sections are built by a correction in two steps (`Big.TwoStep`): near the point of positive
  curvature, then globally on `Lᵏ ⊗ Aᵐ⁰`. The squared distance to a holomorphic section is at
  most `C / k` times the `∂̄` energy.
* The lower bound `c kⁿ` of the dimension (`Big.Lower`): if there were fewer sections than peak
  functions, a nonzero combination of the peak functions would be orthogonal to all of them,
  against the two-step correction. No Schur test and no projection is used.
* A power of `A` with a nonzero section comes from the same lower bound, applied to `A`.
* The vanishing of the remainders (`Big.Siegel`) is an iteration: the bound of the local quotients
  is halved at each step, so no infimum over quotients is taken.
* Lemma 16 (`Big.LocalApprox`) is applied at a point of positive curvature where the section of
  `Lᴺ ⊗ A⁻¹` does not vanish.
-/

public section

open MeasureTheory Metric Set Filter Module Bundle
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Cn n) X]
  [IsManifold 𝓘(ℂ, Cn n) ∞ X]
  [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] {V : Measure X}

/-- `L` is big. -/
theorem exists_section_pow_tensor_dual (hn : 1 ≤ n) (hV : IsVolume n V)
    {A L : HermitianLineBundle n X} (hA : A.IsPositive) (hL : L.IsSemipositive) {x₀ : X}
    (hx : L.IsPositiveAt x₀) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ σ ∈ ((L.pow N).tensor A.dual).sections, σ ≠ 0 := by
  have : Nonempty X := ⟨x₀⟩
  have := preconnectedSpace_of_isRiemannianManifold (n := n) (X := X)
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- a twist `m₀` such that the two-step correction works and `Aᵐ⁰⁺¹` has a nonzero section
  obtain ⟨m₁, hspot⟩ := exists_spot (V := V) hV hA hL hx
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 (exists_section_pow_of_isPositive hn hV hA)
  set m₀ := max m₁ k₁
  obtain ⟨σ, hσ, hσ0⟩ := hk₁ (m₀ + 1) (by omega)
  obtain ⟨S, hS⟩ := hspot m₀ (le_max_left _ _)
  have := isFiniteMeasure_of_goodAtlas S.𝒜
  -- the dimension of the sections of `Lᵏ ⊗ Aᵐ⁰` grows like `kⁿ`
  obtain ⟨c, hc, hlow⟩ := S.exists_le_finrank hn
  obtain ⟨Cd, hup⟩ := exists_section_of_finrank (L := L) hm hσ hσ0
  have hlarge : ∀ᶠ k : ℕ in atTop, (Cd : ℝ) < c * k :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc).eventually_gt_atTop _
  obtain ⟨k, hk, hklow, hk1⟩ := (hlarge.and (hlow.and (eventually_ge_atTop 1))).exists
  refine ⟨k, hk1, hup k hk1 ?_⟩
  have h1 : (Cd : ℝ) * k ^ m < finrank ℂ ((L.pow k).tensor (A.pow m₀)).sections := by
    have h2 : (Cd : ℝ) * k ^ m < c * k * k ^ m :=
      mul_lt_mul_of_pos_right hk (pow_pos (by exact_mod_cast hk1) m)
    refine h2.trans_le (le_trans (le_of_eq ?_) (hklow.trans_eq (by rw [Spot.E, hS])))
    rw [hm, pow_succ]
    ring
  exact_mod_cast h1

/-- **Lemma 16** for semipositive line bundles, near some point of positive curvature. -/
theorem HermitianLineBundle.IsSemipositive.exists_localModel (hV : IsVolume n V)
    {A L : HermitianLineBundle n X} (hA : A.IsPositive) (hL : L.IsSemipositive) {x₀ : X}
    (hx : L.IsPositiveAt x₀) {N : ℕ}
    (hσ : ∃ σ ∈ ((L.pow N).tensor A.dual).sections, σ ≠ 0) :
    ∃ (x : X) (𝓜 : LocalModel L.system V n {x}), 𝓜.HasApprox := by
  obtain ⟨σ, hσ, hσ0⟩ := hσ
  obtain ⟨D⟩ := nonempty_semiData hV hA hL hx hσ hσ0
  have := isFiniteMeasure_of_goodAtlas D.𝒜
  exact ⟨D.x, D.𝓜, D.hasApprox hσ⟩

end FM
