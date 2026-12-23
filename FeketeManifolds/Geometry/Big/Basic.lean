/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Defs
public import FeketeManifolds.Geometry.Positive.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Holomorphic functions on the manifold, read in the charts

Auxiliary facts for the proof of bigness: connectedness, holomorphy in the charts, smoothness of
holomorphic functions, and the identity theorem for sections.
-/

public section

open MeasureTheory Metric Set Filter Module Bundle
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n : ℕ}

variable {X : Type*} [MetricSpace X] [ChartedSpace (Cn n) X]

/-- A compact connected manifold in the sense of the paper is connected, because the distance is
finite. -/
theorem preconnectedSpace_of_isRiemannianManifold
    [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] : PreconnectedSpace X := by
  refine ⟨isPreconnected_of_forall_pair fun x _ y _ ↦ ?_⟩
  have h : Manifold.riemannianEDist 𝓘(ℝ, Cn n) x y < ⊤ := by
    rw [← IsRiemannianManifold.out x y]
    exact edist_lt_top x y
  obtain ⟨γ, h0, h1, hγ, -⟩ := Manifold.exists_lt_of_riemannianEDist_lt h
  refine ⟨γ '' Icc 0 1, subset_univ _, ⟨0, left_mem_Icc.2 zero_le_one, h0⟩,
    ⟨1, right_mem_Icc.2 zero_le_one, h1⟩, ?_⟩
  exact isPreconnected_Icc.image _ hγ.continuousOn

variable [IsManifold 𝓘(ℂ, Cn n) ∞ X]

/-- A holomorphic function on an open set of `X`, read in a chart, is holomorphic. -/
theorem differentiableOn_comp_symm {f : X → ℂ} {U : Set X}
    (hf : MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ) f U) {e : OpenPartialHomeomorph X (Cn n)}
    (he : e ∈ atlas (Cn n) X) :
    DifferentiableOn ℂ (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' U) := by
  have : IsManifold 𝓘(ℂ, Cn n) 1 X := IsManifold.of_le (n := ∞) (by simp)
  rw [← mdifferentiableOn_iff_differentiableOn]
  exact hf.comp ((mdifferentiableOn_atlas_symm he).mono inter_subset_left) inter_subset_right

/-- A holomorphic function in the coordinates is holomorphic on the manifold. -/
theorem mdifferentiableOn_comp_chart {F : Cn n → ℂ} {W : Set (Cn n)} (hF : DifferentiableOn ℂ F W)
    {e : OpenPartialHomeomorph X (Cn n)} (he : e ∈ atlas (Cn n) X) :
    MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ) (F ∘ e) (e.source ∩ e ⁻¹' W) := by
  have : IsManifold 𝓘(ℂ, Cn n) 1 X := IsManifold.of_le (n := ∞) (by simp)
  exact hF.mdifferentiableOn.comp ((mdifferentiableOn_atlas he).mono inter_subset_left)
    inter_subset_right

/-- **The identity theorem** for sections: a nonzero section of a line bundle on a connected
manifold does not vanish identically on any nonempty open set. -/
theorem exists_ne_zero_of_mem_sections [PreconnectedSpace X] (L : HermitianLineBundle n X)
    {s : L.ι → X → ℂ} (hs : s ∈ L.sections) (hs0 : s ≠ 0) {O : Set X} (hO : IsOpen O)
    (hne : O.Nonempty) {i : L.ι} (hOU : O ⊆ L.U i) : ∃ x ∈ O, s i x ≠ 0 := by
  by_contra h
  push Not at h
  have hzero : ∀ y, ∀ i j, y ∈ L.U j → s j y = 0 → s i y = 0 := by
    intro y i j hj h0
    by_cases hi : y ∈ L.U i
    · rw [hs.2.1 i j y ⟨hi, hj⟩, h0, mul_zero]
    · exact hs.2.2 i y hi
  set Z : Set X := {x | ∀ᶠ y in 𝓝 x, ∀ i, s i y = 0}
  have hZo : IsOpen Z := isOpen_iff_mem_nhds.2 fun x hx ↦ hx.eventually_nhds
  have hZc : IsClosed Z := by
    refine isClosed_of_closure_subset fun x hx ↦ ?_
    obtain ⟨j, hj⟩ := L.exists_mem_U x
    set e := chartAt (Cn n) x
    have hxs : x ∈ e.source := mem_chart_source _ x
    have ho : IsOpen (e.target ∩ e.symm ⁻¹' L.U j) := e.isOpen_inter_preimage_symm (L.isOpen_U j)
    have hmem : e x ∈ e.target ∩ e.symm ⁻¹' L.U j :=
      ⟨mem_chart_target _ x, by rw [mem_preimage, e.left_inv hxs]; exact hj⟩
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 ho _ hmem
    have han : AnalyticOnNhd ℂ (s j ∘ e.symm) (ball (e x) ε) :=
      ((differentiableOn_comp_symm (hs.1 j) (chart_mem_atlas (Cn n) x)).mono
        hsub).analyticOnNhd_of_finiteDimensional isOpen_ball
    have hnb : e.source ∩ e ⁻¹' ball (e x) ε ∈ 𝓝 x :=
      (e.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hxs, mem_ball_self hε⟩
    obtain ⟨y, ⟨hys, hyb⟩, hyZ⟩ := mem_closure_iff_nhds.1 hx _ hnb
    have h0 : s j ∘ e.symm =ᶠ[𝓝 (e y)] 0 := by
      have ht : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
        have := e.continuousAt_symm (e.map_source hys)
        rwa [ContinuousAt, e.left_inv hys] at this
      filter_upwards [ht.eventually hyZ] with w hw
      exact hw j
    have hb := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
      hyb h0
    filter_upwards [hnb] with w hw i
    refine hzero w i j ?_ ?_
    · have := (hsub hw.2).2
      rwa [mem_preimage, e.left_inv hw.1] at this
    · have := hb hw.2
      rwa [Function.comp_apply, e.left_inv hw.1] at this
  have hZne : Z.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, ?_⟩
    filter_upwards [hO.mem_nhds hx] with y hy k
    exact hzero y k i (hOU hy) (h y hy)
  have huniv : Z = univ := IsClopen.eq_univ ⟨hZc, hZo⟩ hZne
  refine hs0 (funext₂ fun k x ↦ ?_)
  have : x ∈ Z := huniv ▸ mem_univ x
  exact this.self_of_nhds k

end FM
