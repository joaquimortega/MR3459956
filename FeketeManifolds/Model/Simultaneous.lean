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

omit [V.IsOpenPosMeasure] in
/-- **Theorem 5** for section systems with normal coordinates and approximation at one point. -/
theorem LocalModel.not_sampling_and_interpolation (𝓜 : LocalModel S V n P) (hP : P.Nonempty)
    (hn : 1 ≤ n) (hS : S.IsRegular V n) (hM : 𝓜.HasApprox) (Λ : ℕ → Finset X) :
    ¬(S.IsSamplingArray V n Λ ∧ S.IsInterpolationArray V n Λ) := by
  rintro ⟨⟨k₁, A, B, -, -, hsamp⟩, k₂, C, -, hint⟩
  obtain ⟨x, hx⟩ := hP
  obtain ⟨δ, hδ, -, hsep⟩ := exists_isSeparatedAt_of_interpolation hS C
  have hC : 0 < 𝓜.C := zero_lt_one.trans_le 𝓜.one_le_C
  -- re-index, so that the hypotheses hold for all the indices
  set κ : ℕ → ℕ := fun i ↦ max i (max 1 (max k₁ k₂))
  have h1 : ∀ i, 1 ≤ κ i := fun i ↦ (le_max_left _ _).trans (le_max_right _ _)
  have h2 : ∀ i, k₁ ≤ κ i := fun i ↦
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h3 : ∀ i, k₂ ≤ κ i := fun i ↦
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  set u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hκ : Tendsto κ u atTop :=
    (tendsto_atTop_mono (fun i ↦ le_max_left _ _) tendsto_id).mono_left (Ultrafilter.of_le _)
  have hsepi : ∀ i, IsSeparatedAt δ (κ i) (Λ (κ i)) := fun i ↦
    hsep (κ i) (h1 i) _ (hint _ (h3 i))
  obtain ⟨Γ, hΓ, hlim⟩ := exists_tendstoWeakly u (div_pos hδ hC)
    (Γ := fun i ↦ 𝓜.pull x (κ i) (Λ (κ i)))
    (Eventually.of_forall fun i ↦ 𝓜.isSep_pull hx (h1 i) (hsepi i))
  exact not_isFockSampling_and_isFockInterpolation hn Γ
    ⟨𝓜.isFockSampling_of_tendstoWeakly (x := fun _ ↦ x) hS hM hκ (fun _ ↦ hx) hδ hsepi
      (fun i ↦ hsamp _ (h2 i)) hΓ hlim,
    𝓜.isFockInterpolation_of_tendstoWeakly (x := fun _ ↦ x) hκ (fun _ ↦ hx) hδ
      (fun i ↦ hint _ (h3 i)) hΓ hlim⟩

end FM
