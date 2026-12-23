/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Big.Basic
public import FeketeManifolds.Geometry.Big.Weierstrass
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Weierstrass polydiscs on the manifold

Polydiscs in linear coordinates of the charts, on which a given holomorphic function satisfies the
condition of the Weierstrass division. They exist around every point, and they give the division by
this function with bounds.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n m : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Cn n) X]

/-- A polydisc in linear coordinates `(z', w) ∈ ℂ^m × ℂ` of a chart. -/
structure Disc (n m : ℕ) (X : Type*) where
  /-- The base point of the chart. -/
  a : X
  /-- The centre, in the chart. -/
  c : Cn n
  /-- The linear coordinates. -/
  Λ : ((Fin m → ℂ) × ℂ) ≃L[ℂ] Cn n
  /-- The radius in the first variables. -/
  R : ℝ
  /-- The radius in the last variable. -/
  δ : ℝ
  /-- The radius of a ball of the chart that contains the polydisc. -/
  ρ : ℝ

namespace Disc

variable (P : Disc n m X)

/-- The chart of the polydisc. -/
def e : OpenPartialHomeomorph X (Cn n) := chartAt (Cn n) P.a

/-- From the coordinates of the polydisc to the chart. -/
def coord (p : (Fin m → ℂ) × ℂ) : Cn n := P.c + P.Λ p

/-- From the coordinates of the polydisc to the manifold. -/
def pt (p : (Fin m → ℂ) × ℂ) : X := P.e.symm (P.coord p)

/-- The coordinates of a point. -/
def inv (x : X) : (Fin m → ℂ) × ℂ := P.Λ.symm (P.e x - P.c)

/-- The part of the manifold covered by the polydisc with first radius `r`. -/
def dom (r : ℝ) : Set X := {x | x ∈ P.e.source ∧ P.inv x ∈ ball 0 r ×ˢ ball 0 P.δ}

omit [MetricSpace X] [ChartedSpace (Cn n) X] in
/-- The coordinates of `Λ⁻¹(z - c)` are `z`. -/
theorem coord_symm (z : Cn n) : P.coord (P.Λ.symm (z - P.c)) = z := by
  simp [coord]

/-- The conditions for the division by `σ`, in the open set `Ω`. -/
structure Fits (σ : X → ℂ) (Ω : Set X) : Prop where
  ρ_pos : 0 < P.ρ
  sub : closedBall P.c (4 * P.ρ) ⊆ P.e.target
  symm_mem : ∀ z ∈ closedBall P.c (4 * P.ρ), P.e.symm z ∈ Ω
  mem_ball : ∀ p ∈ closedBall (0 : Fin m → ℂ) P.R ×ˢ closedBall (0 : ℂ) P.δ,
    P.coord p ∈ ball P.c P.ρ
  poly : Weierstrass.IsPolydisc (σ ∘ P.pt) P.R P.δ

variable {P} {σ : X → ℂ} {Ω : Set X}

/-- The points of the polydisc lie in the big ball of the chart. -/
theorem Fits.coord_mem (h : P.Fits σ Ω) {p : (Fin m → ℂ) × ℂ}
    (hp : p ∈ closedBall (0 : Fin m → ℂ) P.R ×ˢ closedBall (0 : ℂ) P.δ) :
    P.coord p ∈ closedBall P.c (4 * P.ρ) :=
  closedBall_subset_closedBall (by linarith [h.ρ_pos]) (ball_subset_closedBall (h.mem_ball p hp))

/-- The points of the polydisc lie in the domain. -/
theorem Fits.pt_mem (h : P.Fits σ Ω) {p : (Fin m → ℂ) × ℂ}
    (hp : p ∈ closedBall (0 : Fin m → ℂ) P.R ×ˢ closedBall (0 : ℂ) P.δ) : P.pt p ∈ Ω :=
  h.symm_mem _ (h.coord_mem hp)

/-- `inv` is a left inverse of `pt` on the polydisc. -/
theorem Fits.inv_pt (h : P.Fits σ Ω) {p : (Fin m → ℂ) × ℂ}
    (hp : p ∈ closedBall (0 : Fin m → ℂ) P.R ×ˢ closedBall (0 : ℂ) P.δ) : P.inv (P.pt p) = p := by
  rw [inv, pt, P.e.right_inv (h.sub (h.coord_mem hp)), coord, add_sub_cancel_left,
    ContinuousLinearEquiv.symm_apply_apply]

/-- `pt` is a left inverse of `inv` on the source of the chart. -/
theorem pt_inv {x : X} (hx : x ∈ P.e.source) : P.pt (P.inv x) = x := by
  rw [pt, inv, coord_symm, P.e.left_inv hx]

/-- The coordinates of a point of a smaller polydisc are in the closed polydisc. -/
theorem closed_of_dom {r : ℝ} (hr : r ≤ P.R) {x : X} (hx : x ∈ P.dom r) :
    P.inv x ∈ closedBall (0 : Fin m → ℂ) P.R ×ˢ closedBall (0 : ℂ) P.δ :=
  ⟨closedBall_subset_closedBall hr (ball_subset_closedBall hx.2.1),
    ball_subset_closedBall hx.2.2⟩

/-- The smaller polydiscs lie in the domain. -/
theorem Fits.mem_of_dom (h : P.Fits σ Ω) {r : ℝ} (hr : r ≤ P.R) {x : X} (hx : x ∈ P.dom r) :
    x ∈ Ω := by
  have := h.pt_mem (closed_of_dom hr hx)
  rwa [pt_inv hx.1] at this

/-- The closure of the polydisc is in the compact image of a ball of the chart. -/
theorem Fits.dom_subset_image (h : P.Fits σ Ω) {r : ℝ} (hr : r ≤ P.R) :
    P.dom r ⊆ P.e.symm '' closedBall P.c (4 * P.ρ) := fun _ hx ↦
  ⟨_, h.coord_mem (closed_of_dom hr hx), pt_inv hx.1⟩

/-- The image of the open polydisc is open. -/
theorem isOpen_dom (r : ℝ) : IsOpen (P.dom r) := by
  have hc : ContinuousOn P.inv P.e.source :=
    P.Λ.symm.continuous.comp_continuousOn (P.e.continuousOn.sub continuousOn_const)
  exact hc.isOpen_inter_preimage P.e.open_source (isOpen_ball.prod isOpen_ball)

variable [IsManifold 𝓘(ℂ, Cn n) ∞ X]

/-- A holomorphic function on `X`, read in the coordinates of a polydisc. -/
theorem Fits.hol_comp (h : P.Fits σ Ω) {f : X → ℂ} {U : Set X}
    (hf : MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ) f U) (hU : IsOpen U)
    (hsub : ∀ z ∈ closedBall P.c (4 * P.ρ), P.e.symm z ∈ U) :
    Weierstrass.Hol P.R P.δ (f ∘ P.pt) := by
  intro z hz ζ hζ
  have hF := differentiableOn_comp_symm hf (e := P.e) (chart_mem_atlas _ _)
  have ho : IsOpen (P.e.target ∩ P.e.symm ⁻¹' U) := P.e.isOpen_inter_preimage_symm hU
  have hp := h.coord_mem (p := (z, ζ)) ⟨hz, hζ⟩
  have han := hF.analyticOnNhd_of_finiteDimensional ho _ ⟨h.sub hp, hsub _ hp⟩
  have hc : AnalyticAt ℂ P.coord (z, ζ) :=
    analyticAt_const.add (P.Λ.toContinuousLinearMap.analyticAt _)
  exact han.comp_of_eq hc rfl

omit [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- A holomorphic function of the coordinates of a polydisc is holomorphic on the manifold. -/
theorem mdifferentiableOn_comp_inv [IsManifold 𝓘(ℂ, Cn n) ∞ X] {q : (Fin m → ℂ) × ℂ → ℂ} {r : ℝ}
    (hq : ∀ p ∈ ball (0 : Fin m → ℂ) r ×ˢ ball (0 : ℂ) P.δ, AnalyticAt ℂ q p) :
    MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ) (q ∘ P.inv) (P.dom r) := by
  set W : Set (Cn n) := (fun z ↦ P.Λ.symm (z - P.c)) ⁻¹'
    (ball (0 : Fin m → ℂ) r ×ˢ ball (0 : ℂ) P.δ)
  have hF : DifferentiableOn ℂ (fun z ↦ q (P.Λ.symm (z - P.c))) W := fun z hz ↦
    ((hq _ hz).differentiableAt.comp z (P.Λ.symm.differentiableAt.comp z
      (differentiableAt_id.sub_const _))).differentiableWithinAt
  exact mdifferentiableOn_comp_chart hF (e := P.e) (chart_mem_atlas _ _)

/-- Coordinates of `ℂⁿ` with a given last direction. -/
private theorem exists_coordinates (hn : n = m + 1) {v : Cn n} (hv : v ≠ 0) :
    ∃ Λ : ((Fin m → ℂ) × ℂ) ≃L[ℂ] Cn n, Λ (0, 1) = v := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (ℂ ∙ v)
  have hrank : finrank ℂ W = finrank ℂ (Fin m → ℂ) := by
    have := Submodule.finrank_add_eq_of_isCompl hW
    rw [finrank_span_singleton hv, finrank_euclideanSpace_fin] at this
    rw [finrank_fin_fun]
    omega
  let f : (Fin m → ℂ) ≃ₗ[ℂ] W := LinearEquiv.ofFinrankEq _ _ hrank.symm
  let g : ℂ ≃ₗ[ℂ] (ℂ ∙ v) := LinearEquiv.toSpanNonzeroSingleton ℂ (Cn n) v hv
  let Λ : ((Fin m → ℂ) × ℂ) ≃ₗ[ℂ] Cn n := (f.prodCongr g).trans
    ((LinearEquiv.prodComm ℂ _ _).trans (Submodule.prodEquivOfIsCompl _ _ hW))
  refine ⟨Λ.toContinuousLinearEquiv, ?_⟩
  simp [Λ, g]

omit [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- Near the center of a chart there is another point where `σ` does not vanish. -/
private theorem exists_ne_center (hn : n = m + 1)
    (h0 : ∀ O : Set X, IsOpen O → O.Nonempty → O ⊆ Ω → ∃ x ∈ O, σ x ≠ 0) {x : X}
    (hxs : x ∈ (chartAt (Cn n) x).source) {ρ : ℝ} (hρ : 0 < ρ)
    (hbsub : ball (chartAt (Cn n) x x) ρ ⊆
      (chartAt (Cn n) x).target ∩ (chartAt (Cn n) x).symm ⁻¹' Ω)
    (hF : AnalyticOnNhd ℂ (σ ∘ (chartAt (Cn n) x).symm) (ball (chartAt (Cn n) x x) ρ)) :
    ∃ z ∈ ball (chartAt (Cn n) x x) ρ, σ ((chartAt (Cn n) x).symm z) ≠ 0 ∧
      z ≠ chartAt (Cn n) x x := by
  set f := chartAt (Cn n) x
  set c := f x
  have : Nontrivial (Cn n) := by
    refine Module.nontrivial_of_finrank_pos (R := ℂ) ?_
    rw [finrank_euclideanSpace_fin]; omega
  have hO : IsOpen (f.source ∩ f ⁻¹' ball c ρ) := f.isOpen_inter_preimage isOpen_ball
  obtain ⟨y, hy, hy0⟩ := h0 _ hO ⟨x, hxs, mem_ball_self hρ⟩ fun y hy ↦ by
    have := (hbsub hy.2).2
    rwa [mem_preimage, f.left_inv hy.1] at this
  have hopen : IsOpen (ball c ρ ∩ (σ ∘ f.symm) ⁻¹' {0}ᶜ) :=
    hF.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_compl_singleton
  have hne : (ball c ρ ∩ (σ ∘ f.symm) ⁻¹' {0}ᶜ).Nonempty :=
    ⟨f y, hy.2, by simpa [f.left_inv hy.1] using hy0⟩
  obtain ⟨z, hz, hzc⟩ := (dense_compl_singleton (X := Cn n) c).inter_open_nonempty _ hopen hne
  exact ⟨z, hz.1, hz.2, hzc⟩

/-- **Weierstrass polydiscs exist** around every point. -/
theorem exists_fits (hn : n = m + 1) (hΩ : IsOpen Ω)
    (hσ : MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ) σ Ω)
    (h0 : ∀ O : Set X, IsOpen O → O.Nonempty → O ⊆ Ω → ∃ x ∈ O, σ x ≠ 0) {x : X} (hx : x ∈ Ω) :
    ∃ P : Disc n m X, P.Fits σ Ω ∧ 0 < P.R ∧ x ∈ P.dom (P.R / 2) := by
  set f := chartAt (Cn n) x
  set c := f x with hc
  have hxs : x ∈ f.source := mem_chart_source _ x
  have ho : IsOpen (f.target ∩ f.symm ⁻¹' Ω) := f.isOpen_inter_preimage_symm hΩ
  have hmem : c ∈ f.target ∩ f.symm ⁻¹' Ω :=
    ⟨mem_chart_target _ x, by rw [mem_preimage, hc, f.left_inv hxs]; exact hx⟩
  obtain ⟨ε, hε, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (ho.mem_nhds hmem)
  set ρ := ε / 4 with hρdef
  have hρ : 0 < ρ := by positivity
  have h4 : closedBall c (4 * ρ) ⊆ f.target ∩ f.symm ⁻¹' Ω := by
    rwa [hρdef, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
  have hbsub : ball c ρ ⊆ f.target ∩ f.symm ⁻¹' Ω :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans h4
  have hF : AnalyticOnNhd ℂ (σ ∘ f.symm) (ball c ρ) :=
    DifferentiableOn.analyticOnNhd_of_finiteDimensional
      ((differentiableOn_comp_symm hσ (e := f) (chart_mem_atlas _ _)).mono hbsub) isOpen_ball
  obtain ⟨z₁, hz₁, hz₁0, hz₁c⟩ := exists_ne_center hn h0 hxs hρ hbsub hF
  set v := z₁ - c with hv
  have hv0 : v ≠ 0 := sub_ne_zero.2 hz₁c
  have hvρ : ‖v‖ < ρ := by rwa [mem_ball, dist_eq_norm] at hz₁
  obtain ⟨Λ, hΛ⟩ := exists_coordinates hn hv0
  set g : ℂ → ℂ := fun t ↦ σ (f.symm (c + t • v)) with hg
  have hline : ∀ t : ℂ, ‖t‖ ≤ 1 → c + t • v ∈ ball c ρ := fun t ht ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans_lt hvρ
  have hgan : AnalyticOnNhd ℂ g (closedBall 0 1) := fun t ht ↦
    (hF _ (hline t (mem_closedBall_zero_iff.1 ht))).comp_of_eq
      (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) rfl
  have hiso : ∀ᶠ t in 𝓝[≠] (0 : ℂ), g t ≠ 0 := by
    rcases (hgan 0 (mem_closedBall_self zero_le_one)).eventually_eq_zero_or_eventually_ne_zero
      with h | h
    · have := hgan.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_closedBall _ _).isPreconnected (mem_closedBall_self zero_le_one) h
      have h1 := this (show (1 : ℂ) ∈ closedBall (0 : ℂ) 1 by simp)
      refine absurd ?_ hz₁0
      simpa [hg, hv] using h1
    · exact h
  obtain ⟨r, hr, hrg⟩ := Metric.mem_nhdsWithin_iff.1 hiso
  set δ := min (r / 2) (1 / 2)
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hcoord : ∀ ζ : ℂ, c + Λ (0, ζ) = c + ζ • v := fun ζ ↦ by
    rw [← hΛ, ← map_smul]
    congr 2
    exact Prod.ext (smul_zero ζ).symm (by simp)
  have hgne : ∀ ζ ∈ sphere (0 : ℂ) δ, g ζ ≠ 0 := fun ζ hζ ↦ by
    rw [mem_sphere_zero_iff_norm] at hζ
    refine hrg ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, hζ]
      exact (min_le_left _ _).trans_lt (by linarith)
    · rw [mem_compl_singleton_iff]
      rintro rfl
      rw [norm_zero] at hζ
      exact hδ.ne hζ
  -- the radius in the first variables
  have hsmall : ∀ᶠ z' in 𝓝 (0 : Fin m → ℂ), ∀ ζ ∈ closedBall (0 : ℂ) δ,
      c + Λ (z', ζ) ∈ ball c ρ := by
    refine (isCompact_closedBall (0 : ℂ) δ).eventually_forall_of_forall_eventually fun ζ hζ ↦ ?_
    have hcont : Continuous fun p : (Fin m → ℂ) × ℂ ↦ c + Λ p := continuous_const.add Λ.continuous
    refine (isOpen_ball.preimage hcont).mem_nhds ?_
    rw [mem_preimage, hcoord]
    rw [mem_closedBall_zero_iff] at hζ
    exact hline ζ (by linarith)
  have hne : ∀ᶠ z' in 𝓝 (0 : Fin m → ℂ), ∀ ζ ∈ sphere (0 : ℂ) δ,
      σ (f.symm (c + Λ (z', ζ))) ≠ 0 := by
    refine (isCompact_sphere (0 : ℂ) δ).eventually_forall_of_forall_eventually fun ζ hζ ↦ ?_
    have hmemb : c + Λ (0, ζ) ∈ ball c ρ := by
      rw [hcoord]
      rw [mem_sphere_zero_iff_norm] at hζ
      exact hline ζ (by linarith)
    have hcont : ContinuousAt (fun p : (Fin m → ℂ) × ℂ ↦ σ (f.symm (c + Λ p))) (0, ζ) :=
      ContinuousAt.comp (f := fun p : (Fin m → ℂ) × ℂ ↦ c + Λ p) (g := σ ∘ f.symm)
        (hF _ hmemb).continuousAt (continuous_const.add Λ.continuous).continuousAt
    refine hcont.eventually_ne ?_
    rw [hcoord]
    exact hgne ζ hζ
  obtain ⟨s, hs, hsub'⟩ := Metric.eventually_nhds_iff_ball.1 (hsmall.and hne)
  have hR : 0 < s / 2 := by positivity
  have hin : ∀ z' ∈ closedBall (0 : Fin m → ℂ) (s / 2), z' ∈ ball (0 : Fin m → ℂ) s :=
    fun z' hz' ↦ closedBall_subset_ball (by linarith) hz'
  let P : Disc n m X := ⟨x, c, Λ, s / 2, δ, ρ⟩
  have hPmem : ∀ p ∈ closedBall (0 : Fin m → ℂ) (s / 2) ×ˢ closedBall (0 : ℂ) δ,
      c + Λ p ∈ ball c ρ := fun p hp ↦ (hsub' _ (hin _ hp.1)).1 _ hp.2
  have hfits : P.Fits σ Ω := by
    refine ⟨hρ, fun z hz ↦ (h4 hz).1, fun z hz ↦ (h4 hz).2, hPmem, hR, hδ, ?_,
      fun z' hz' ζ hζ ↦ (hsub' _ (hin _ hz')).2 ζ hζ⟩
    intro z' hz' ζ hζ
    exact (hF _ (hPmem (z', ζ) ⟨hz', hζ⟩)).comp_of_eq
      (analyticAt_const.add (Λ.toContinuousLinearMap.analyticAt _)) rfl
  refine ⟨P, hfits, hR, hxs, ?_⟩
  have h0' : P.inv x = 0 := by
    change Λ.symm (f x - c) = 0
    rw [← hc, sub_self, map_zero]
  rw [h0']
  exact ⟨mem_ball_self (half_pos hR), mem_ball_self hδ⟩

/-- **The division lemma**: on compact sets a holomorphic function `f` is bounded by the values
of `f σ`. -/
theorem exists_norm_le_of_norm_mul_le (hn : n = m + 1) (hΩ : IsOpen Ω)
    (hσ : MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ) σ Ω)
    (h0 : ∀ O : Set X, IsOpen O → O.Nonempty → O ⊆ Ω → ∃ x ∈ O, σ x ≠ 0) {K : Set X}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → ℂ, MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ) f Ω → ∀ M : ℝ, 0 ≤ M →
      (∀ x ∈ Ω, ‖f x * σ x‖ ≤ M) → ∀ x ∈ K, ‖f x‖ ≤ C * M := by
  have H : ∀ y : K, ∃ P : Disc n m X, P.Fits σ Ω ∧ 0 < P.R ∧ y.val ∈ P.dom (P.R / 2) :=
    fun y ↦ exists_fits hn hΩ hσ h0 (hKΩ y.property)
  choose P hP hR hyP using H
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun y : K ↦ (P y).dom ((P y).R / 2))
    (fun y ↦ isOpen_dom _) fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hyP _⟩
  -- the lower bound of `σ` on the distinguished circles
  have hmin : ∀ y : K, ∃ C : ℝ, 0 ≤ C ∧ ∀ z' ∈ closedBall (0 : Fin m → ℂ) (P y).R,
      ∀ ζ ∈ sphere (0 : ℂ) (P y).δ, ‖(σ ((P y).pt (z', ζ)))⁻¹‖ ≤ C := by
    intro y
    have hK' : IsCompact (closedBall (0 : Fin m → ℂ) (P y).R ×ˢ sphere (0 : ℂ) (P y).δ) :=
      (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
    obtain ⟨C, hC⟩ := hK'.exists_bound_of_continuousOn (f := fun p ↦ (σ ((P y).pt p))⁻¹)
      fun p hp ↦ (((hP y).poly.hol p.1 hp.1 p.2
        (sphere_subset_closedBall hp.2)).continuousAt.inv₀
          ((hP y).poly.ne_zero p.1 hp.1 p.2 hp.2)).continuousWithinAt
    exact ⟨max C 0, le_max_right _ _, fun z' hz' ζ hζ ↦
      (hC (z', ζ) ⟨hz', hζ⟩).trans (le_max_left _ _)⟩
  choose C hC0 hC using hmin
  refine ⟨∑ y ∈ t, C y, Finset.sum_nonneg fun y _ ↦ hC0 y, fun f hf M hM hfσ x hx ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
  have hR2 : (P y).R / 2 ≤ (P y).R := by linarith [hR y]
  have hcl := closed_of_dom (P := P y) hR2 hxy
  have hhol := (hP y).hol_comp hf hΩ (hP y).symm_mem
  have hbound : ‖(f ∘ (P y).pt) (((P y).inv x).1, ((P y).inv x).2)‖ ≤ C y * M := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) (P y).δ)
      (f := fun ζ ↦ (f ∘ (P y).pt) (((P y).inv x).1, ζ)) isBounded_ball
      (DifferentiableOn.diffContOnCl fun ζ hζ ↦ (hhol _ hcl.1 ζ
        (closure_ball_subset_closedBall hζ)).curry_right.differentiableAt.differentiableWithinAt)
      (fun ζ hζ ↦ ?_) (subset_closure hxy.2.2)
    rw [frontier_ball _ (hP y).poly.δ_pos.ne'] at hζ
    have hne := (hP y).poly.ne_zero _ hcl.1 ζ hζ
    have h1 := hfσ _ ((hP y).pt_mem (p := (((P y).inv x).1, ζ))
      ⟨hcl.1, sphere_subset_closedBall hζ⟩)
    have h2 := hC y _ hcl.1 ζ hζ
    calc ‖(f ∘ (P y).pt) (((P y).inv x).1, ζ)‖
        = ‖f ((P y).pt (((P y).inv x).1, ζ)) * σ ((P y).pt (((P y).inv x).1, ζ))‖ *
            ‖(σ ((P y).pt (((P y).inv x).1, ζ)))⁻¹‖ := by
          rw [← norm_mul, mul_inv_cancel_right₀ (b := σ ((P y).pt (((P y).inv x).1, ζ))) hne]
          rfl
      _ ≤ M * C y := mul_le_mul h1 h2 (norm_nonneg _) hM
      _ = C y * M := mul_comm _ _
  rw [Prod.mk.eta, Function.comp_apply, pt_inv hxy.1] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun y _ ↦ hC0 y) hy) hM)

end Disc

end FM
