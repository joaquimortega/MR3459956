/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Big.Basic

/-!
# The quotient of two sections

A section of `Lᵏ ⊗ Aᵐ` that is locally a holomorphic multiple of a nonzero section of `Aᵐ⁺¹` is
the product of it with a section of `Lᵏ ⊗ A⁻¹`.
-/

public section

open MeasureTheory Metric Set Filter Module Bundle
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Cn n) X]
  [IsManifold 𝓘(ℂ, Cn n) ∞ X] [PreconnectedSpace X]

/-- The zeros of a nonzero section are thin. -/
private theorem neBot_nhdsWithin_ne_zero {A : HermitianLineBundle n X} {m₀ : ℕ} {σ : A.ι → X → ℂ}
    (hσ : σ ∈ (A.pow (m₀ + 1)).sections) (hσ0 : σ ≠ 0) {iA : A.ι} {x : X} (hx : x ∈ A.U iA) :
    (𝓝[{y | σ iA y ≠ 0}] x).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_nhds]
  intro t ht
  obtain ⟨O, hOt, hO, hxO⟩ := _root_.mem_nhds_iff.1 (inter_mem ht ((A.isOpen_U iA).mem_nhds hx))
  obtain ⟨y, hy, hy0⟩ := exists_ne_zero_of_mem_sections (A.pow (m₀ + 1)) hσ hσ0 hO ⟨x, hxO⟩
    (i := iA) fun y hy ↦ (hOt hy).2
  exact ⟨y, (hOt hy).1, hy0⟩

omit [IsManifold 𝓘(ℂ, Cn n) ∞ X] [PreconnectedSpace X] in
/-- The quotients in two frames are related by the transition function, by continuity from the
complement of the zeros of `σ`. -/
private theorem eq_transition_of_quotient {L A : HermitianLineBundle n X} {k m₀ : ℕ}
    {σ : A.ι → X → ℂ} (hσ : σ ∈ (A.pow (m₀ + 1)).sections) {s : L.ι × A.ι → X → ℂ}
    (hs : s ∈ ((L.pow k).tensor (A.pow m₀)).sections) {τ : L.ι × A.ι → X → ℂ}
    (hτs : ∀ (i : L.ι × A.ι) (x : X), x ∈ L.U i.1 ∩ A.U i.2 → s i x = τ i x * σ i.2 x)
    {i j : L.ι × A.ι} {x : X} [(𝓝[{y | σ i.2 y ≠ 0}] x).NeBot] (hi : x ∈ L.U i.1 ∩ A.U i.2)
    (hj : x ∈ L.U j.1 ∩ A.U j.2) {Wi Wj : Set X} (hWi : Wi ∈ 𝓝 x) (hWj : Wj ∈ 𝓝 x)
    {Fi Fj : X → ℂ} (hFi : ContinuousOn Fi Wi) (hFj : ContinuousOn Fj Wj)
    (hτi : ∀ y ∈ Wi, τ i y = Fi y) (hτj : ∀ y ∈ Wj, τ j y = Fj y) :
    Fi x = (L.g i.1 j.1 x ^ k * A.g j.2 i.2 x) * Fj x := by
  set G : X → ℂ := fun y ↦ L.g i.1 j.1 y ^ k * A.g j.2 i.2 y * Fj y
  have hN : Wi ∩ Wj ∩ ((L.U i.1 ∩ A.U i.2) ∩ (L.U j.1 ∩ A.U j.2)) ∈ 𝓝 x :=
    inter_mem (inter_mem hWi hWj)
      ((((L.isOpen_U _).inter (A.isOpen_U _)).inter
        ((L.isOpen_U _).inter (A.isOpen_U _))).mem_nhds ⟨hi, hj⟩)
  have h1 : Tendsto Fi (𝓝[{y | σ i.2 y ≠ 0}] x) (𝓝 (Fi x)) :=
    (hFi.continuousAt hWi).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto G (𝓝[{y | σ i.2 y ≠ 0}] x) (𝓝 (G x)) := by
    refine (ContinuousAt.tendsto ?_).mono_left nhdsWithin_le_nhds
    have ho : IsOpen (L.U i.1 ∩ L.U j.1) := (L.isOpen_U _).inter (L.isOpen_U _)
    have ho' : IsOpen (A.U j.2 ∩ A.U i.2) := (A.isOpen_U _).inter (A.isOpen_U _)
    refine ((ContinuousAt.pow ?_ k).mul ?_).mul (hFj.continuousAt hWj)
    · exact (L.mdifferentiableOn_g _ _).continuousOn.continuousAt (ho.mem_nhds ⟨hi.1, hj.1⟩)
    · exact (A.mdifferentiableOn_g _ _).continuousOn.continuousAt (ho'.mem_nhds ⟨hj.2, hi.2⟩)
  have h3 : Fi =ᶠ[𝓝[{y | σ i.2 y ≠ 0}] x] G := by
    filter_upwards [nhdsWithin_le_nhds hN, self_mem_nhdsWithin] with y hy hy0
    obtain ⟨⟨hyi, hyj⟩, hyU⟩ := hy
    have hA : A.g i.2 j.2 y * A.g j.2 i.2 y = 1 := by
      rw [A.g_mul i.2 j.2 i.2 y ⟨⟨hyU.1.2, hyU.2.2⟩, hyU.1.2⟩, A.g_self _ y hyU.1.2]
    have e1 := hτs i y hyU.1
    have e2 := hτs j y hyU.2
    rw [hτi y hyi] at e1
    rw [hτj y hyj] at e2
    have e3 := hs.2.1 i j y ⟨hyU.1, hyU.2⟩
    change s i y = (L.g i.1 j.1 y ^ k * A.g i.2 j.2 y ^ m₀) * s j y at e3
    have e4 : σ i.2 y = A.g i.2 j.2 y ^ (m₀ + 1) * σ j.2 y :=
      hσ.2.1 i.2 j.2 y ⟨hyU.1.2, hyU.2.2⟩
    refine mul_right_cancel₀ (show σ i.2 y ≠ 0 from hy0) ?_
    rw [← e1, e3, e2, e4]
    simp only [G]
    linear_combination (-(L.g i.1 j.1 y ^ k * A.g i.2 j.2 y ^ m₀ * Fj y * σ j.2 y)) * hA
  exact tendsto_nhds_unique (h1.congr' h3) h2

/-- **The quotient section.** -/
theorem exists_quotient_section (L A : HermitianLineBundle n X) (k m₀ : ℕ)
    {σ : A.ι → X → ℂ} (hσ : σ ∈ (A.pow (m₀ + 1)).sections) (hσ0 : σ ≠ 0)
    {s : L.ι × A.ι → X → ℂ} (hs : s ∈ ((L.pow k).tensor (A.pow m₀)).sections) (hs0 : s ≠ 0)
    (hloc : ∀ x : X, ∃ (O : Set X) (iL : L.ι) (iA : A.ι) (q : X → ℂ), IsOpen O ∧ x ∈ O ∧
      O ⊆ L.U iL ∩ A.U iA ∧ MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ) q O ∧
      ∀ y ∈ O, s (iL, iA) y = q y * σ iA y) :
    ∃ τ ∈ ((L.pow k).tensor A.dual).sections, τ ≠ 0 := by
  classical
  have hdense : ∀ (iA : A.ι) (x : X), x ∈ A.U iA → (𝓝[{y | σ iA y ≠ 0}] x).NeBot :=
    fun iA x hx ↦ neBot_nhdsWithin_ne_zero hσ hσ0 hx
  set E := (L.pow k).tensor A.dual
  let τ : L.ι × A.ι → X → ℂ := fun i x ↦
    if x ∈ L.U i.1 ∩ A.U i.2 then limUnder (𝓝[{y | σ i.2 y ≠ 0}] x) (fun y ↦ s i y / σ i.2 y)
    else 0
  -- the local formula
  have key : ∀ (i : L.ι × A.ι) (x : X), x ∈ L.U i.1 ∩ A.U i.2 → ∃ F : X → ℂ, ∃ W : Set X,
      IsOpen W ∧ x ∈ W ∧ W ⊆ L.U i.1 ∩ A.U i.2 ∧ MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ) F W ∧
      (∀ y ∈ W, s i y = F y * σ i.2 y) ∧ ∀ y ∈ W, τ i y = F y := by
    intro i x hx
    obtain ⟨O, iL, iA, q, hO, hxO, hOU, hq, hsq⟩ := hloc x
    set W := O ∩ (L.U i.1 ∩ A.U i.2)
    have hWo : IsOpen W := hO.inter ((L.isOpen_U _).inter (A.isOpen_U _))
    set F : X → ℂ := fun y ↦ L.g i.1 iL y ^ k * A.g iA i.2 y * q y with hF
    have hFd : MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ) F W := by
      refine (MDifferentiableOn.mul ?_ ?_).mul (hq.mono inter_subset_left)
      · have h : W ⊆ L.U i.1 ∩ L.U iL := fun y hy ↦ ⟨hy.2.1, (hOU hy.1).1⟩
        exact ((L.mdifferentiableOn_g i.1 iL).mono h).pow k
      · have h : W ⊆ A.U iA ∩ A.U i.2 := fun y hy ↦ ⟨(hOU hy.1).2, hy.2.2⟩
        exact (A.mdifferentiableOn_g iA i.2).mono h
    have heq : ∀ y ∈ W, s i y = F y * σ i.2 y := by
      intro y hy
      have h1 := hs.2.1 i (iL, iA) y ⟨hy.2, hOU hy.1⟩
      have h2 : σ i.2 y = A.g i.2 iA y ^ (m₀ + 1) * σ iA y :=
        hσ.2.1 i.2 iA y ⟨hy.2.2, (hOU hy.1).2⟩
      have h3 : A.g iA i.2 y * A.g i.2 iA y = 1 := by
        rw [A.g_mul iA i.2 iA y ⟨⟨(hOU hy.1).2, hy.2.2⟩, (hOU hy.1).2⟩,
          A.g_self iA y (hOU hy.1).2]
      change s i y = (L.g i.1 iL y ^ k * A.g i.2 iA y ^ m₀) * s (iL, iA) y at h1
      rw [h1, h2, hsq y hy.1, hF]
      linear_combination (-(L.g i.1 iL y ^ k * A.g i.2 iA y ^ m₀ * q y * σ iA y)) * h3
    refine ⟨F, W, hWo, ⟨hxO, hx⟩, inter_subset_right, hFd, heq, fun y hy ↦ ?_⟩
    have := hdense i.2 y hy.2.2
    change (if y ∈ L.U i.1 ∩ A.U i.2 then _ else 0) = F y
    rw [ite_eq_left hy.2]
    refine Tendsto.limUnder_eq ?_
    have hFc : ContinuousAt F y := (hFd.continuousOn).continuousAt (hWo.mem_nhds hy)
    refine (hFc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hWo.mem_nhds hy), self_mem_nhdsWithin] with z hz hz0
    rw [heq z hz, mul_div_cancel_right₀ _ (show σ i.2 z ≠ 0 from hz0)]
  have hτs : ∀ (i : L.ι × A.ι) (x : X), x ∈ L.U i.1 ∩ A.U i.2 → s i x = τ i x * σ i.2 x := by
    intro i x hx
    obtain ⟨F, W, -, hxW, -, -, heq, hτ⟩ := key i x hx
    rw [hτ x hxW, heq x hxW]
  have hτ : τ ∈ E.sections := by
    refine ⟨fun i x hx ↦ ?_, fun i j x hx ↦ ?_, fun i x hx ↦ ite_eq_right hx⟩
    · obtain ⟨F, W, hWo, hxW, -, hF, -, hτF⟩ := key i x hx
      refine MDifferentiableAt.mdifferentiableWithinAt ?_
      exact (hF.mdifferentiableAt (hWo.mem_nhds hxW)).congr_of_eventuallyEq
        (eventually_of_mem (hWo.mem_nhds hxW) hτF)
    · have hi : x ∈ L.U i.1 ∩ A.U i.2 := hx.1
      have hj : x ∈ L.U j.1 ∩ A.U j.2 := hx.2
      obtain ⟨Fi, Wi, hWio, hxi, -, hFi, -, hτi⟩ := key i x hi
      obtain ⟨Fj, Wj, hWjo, hxj, -, hFj, -, hτj⟩ := key j x hj
      change τ i x = (L.g i.1 j.1 x ^ k * A.g j.2 i.2 x) * τ j x
      have := hdense i.2 x hi.2
      rw [hτi x hxi, hτj x hxj]
      refine eq_transition_of_quotient hσ hs hτs hi hj (hWio.mem_nhds hxi) (hWjo.mem_nhds hxj)
        hFi.continuousOn hFj.continuousOn hτi hτj
  refine ⟨τ, hτ, fun h0 ↦ hs0 (funext₂ fun i x ↦ ?_)⟩
  by_cases hx : x ∈ L.U i.1 ∩ A.U i.2
  · rw [hτs i x hx, h0]
    exact zero_mul _
  · exact hs.2.2 i x hx

end FM
