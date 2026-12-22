/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Kernel
public import FeketeManifolds.Fock.Basic
public import FeketeManifolds.Model.Defs

/-!
# The local model at a fixed scale, and weak limits of arrays (Theorem 6)

The centres `x i` of the normal coordinates may change with the index: this is needed in Section 9.
The index `i` runs along a filter, so that subsequences and ultrafilters are included.
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace FM

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure] {S : SectionSystem X} {n : ℕ}
  {β : X → ℝ}
  {P : Set X}

namespace LocalModel

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- The size of a section in the scaled normal coordinates. -/
theorem norm_loc (𝓜 : LocalModel S V n P) {x : X} (hx : x ∈ P) {k : ℕ} (hk : 1 ≤ k) {w : Cn n}
    (hw : ‖w‖ < 𝓜.r₀ * √k) (s : X → ℂ) : ∃ ε : ℝ, |ε| ≤ 𝓜.C * ‖w‖ ^ 3 / √k ∧ |ε| ≤ ‖w‖ ^ 2 / 8 ∧
      ‖𝓜.loc x k s w‖ = Real.exp (‖w‖ ^ 2 / 2 + ε) * ‖s (𝓜.T x k w)‖ := by
  sorry

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- Sections are holomorphic in the scaled normal coordinates. -/
theorem differentiableOn_loc (𝓜 : LocalModel S V n P) {x : X} (hx : x ∈ P) {k : ℕ} (hk : 1 ≤ k)
    {s : X → ℂ} (hs : s ∈ S.H k) : DifferentiableOn ℂ (𝓜.loc x k s) (ball 0 (𝓜.r₀ * √k)) := by
  sorry

/-- Change of variables in the scaled normal coordinates. -/
theorem integral_image (𝓜 : LocalModel S V n P) {x : X} (hx : x ∈ P) {k : ℕ} (hk : 1 ≤ k) {R : ℝ}
    (hR : R ≤ 𝓜.r₀ * √k) (g : X → ℝ) :
    (k : ℝ) ^ n * ∫ y in 𝓜.T x k '' ball 0 R, g y ∂V =
      ∫ w in ball (0 : Cn n) R, g (𝓜.T x k w) * 𝓜.J₀ x ((√k)⁻¹ • w) := by
  sorry

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- The sets of a separated array are separated in the scaled coordinates. -/
theorem isSep_pull (𝓜 : LocalModel S V n P) {x : X} (hx : x ∈ P) {k : ℕ} (hk : 1 ≤ k) {δ : ℝ}
    {Λ : Finset X} (hΛ : IsSeparatedAt δ k Λ) : IsSep (δ / 𝓜.C) (𝓜.pull x k Λ) := by
  sorry

variable {ι : Type*} {l : Filter ι} [l.NeBot] {κ : ι → ℕ} {x : ι → X} {Λ : ι → Finset X}
  {Γ : Set (Cn n)}

/-- **Theorem 6**, sampling part. -/
theorem isFockSampling_of_tendstoWeakly (𝓜 : LocalModel S V n P) (hS : S.IsRegular V n)
    (hM : 𝓜.HasApprox) (hκ : Tendsto κ l atTop) (hx : ∀ i, x i ∈ P) {δ A B : ℝ} (hδ : 0 < δ)
    (hB : 0 < B) (hsep : ∀ i, IsSeparatedAt δ (κ i) (Λ i))
    (hΛ : ∀ i, IsSamplingFor V (S.H (κ i)) ((κ i : ℝ) ^ n) (Λ i) A B) (hΓ : IsSep (δ / 𝓜.C) Γ)
    (h : TendstoWeakly (fun i ↦ 𝓜.pull (x i) (κ i) (Λ i)) l Γ) : IsFockSampling Γ := by
  sorry

/-- **Theorem 6**, interpolation part. -/
theorem isFockInterpolation_of_tendstoWeakly (𝓜 : LocalModel S V n P)
    (hκ : Tendsto κ l atTop) (hx : ∀ i, x i ∈ P) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hsep : ∀ i, IsSeparatedAt δ (κ i) (Λ i))
    (hΛ : ∀ i, IsInterpolationFor V (S.H (κ i)) ((κ i : ℝ) ^ n) (Λ i) C)
    (hΓ : IsSep (δ / 𝓜.C) Γ) (h : TendstoWeakly (fun i ↦ 𝓜.pull (x i) (κ i) (Λ i)) l Γ) :
    IsFockInterpolation Γ := by
  sorry

/-- Bounded sections, at levels that tend to infinity, have limits in the scaled coordinates. -/
theorem exists_tendsto_loc {l : Ultrafilter ι} (𝓜 : LocalModel S V n P) (hκ : Tendsto κ l atTop)
    (hx : ∀ i, x i ∈ P) {s : ι → X → ℂ} (hs : ∀ i, s i ∈ S.H (κ i)) (h1 : ∀ i y, ‖s i y‖ ≤ 1) :
    ∃ f : Cn n → ℂ, Differentiable ℂ f ∧ (∀ w, ‖f w‖ ≤ Real.exp (‖w‖ ^ 2 / 2)) ∧
      ∀ M : ℝ, TendstoUniformlyOn (fun i ↦ 𝓜.loc (x i) (κ i) (s i)) f l (closedBall 0 M) := by
  sorry

end LocalModel

end FM
