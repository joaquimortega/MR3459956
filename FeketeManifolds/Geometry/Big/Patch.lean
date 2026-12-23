/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Big.Disc
public import FeketeManifolds.Geometry.Regular
public import FeketeManifolds.Dbar.Local
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Patching the local quotients

If a section `s` of `Lᵏ ⊗ Aᵐ` is within `N` of a multiple of the section `σ` on each of the
polydiscs of a cover, then on each polydisc it is within `C Bᵏ N` of a multiple of `σ` by one
global entire function: the local quotients are patched with a partition of unity and a
`∂̄`-equation.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle TauCeti
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n m : ℕ}

/-- The Levi form of `|z - c|²` is the identity. -/
theorem levi_norm_sq_sub (c z v : Cn n) : levi (fun w ↦ ‖w - c‖ ^ 2) z v = ‖v‖ ^ 2 := by
  have hf : ContDiff ℝ 2 (fun w : Cn n ↦ ‖w - c‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have h1 : ∀ w b : Cn n, fderiv ℝ (fun w ↦ ‖w - c‖ ^ 2) w b = 2 * inner ℝ b (w - c) := by
    intro w b
    have h : HasFDerivAt (fun w : Cn n ↦ ‖w - c‖ ^ 2)
        (2 • (innerSL ℝ (w - c)).comp (ContinuousLinearMap.id ℝ (Cn n))) w :=
      ((hasFDerivAt_id w).sub_const c).norm_sq
    rw [h.fderiv]
    have e : (2 • (innerSL ℝ (w - c)).comp (ContinuousLinearMap.id ℝ (Cn n))) b =
        2 * inner ℝ (w - c) b := by
      rw [two_smul, add_apply, two_mul]
      rfl
    rw [e, real_inner_comm]
  have h3 : ∀ a b, hess (fun w : Cn n ↦ ‖w - c‖ ^ 2) z a b = 2 * inner ℝ b a := by
    intro a b
    have hd : DifferentiableAt ℝ (fderiv ℝ (fun w : Cn n ↦ ‖w - c‖ ^ 2)) z :=
      ((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) z
    have h4 : fderiv ℝ (fun w ↦ fderiv ℝ (fun w : Cn n ↦ ‖w - c‖ ^ 2) w b) z a =
        hess (fun w : Cn n ↦ ‖w - c‖ ^ 2) z a b := by
      rw [fderiv_clm_apply hd (differentiableAt_const b)]
      simp [hess]
    have h5 : HasFDerivAt (fun w : Cn n ↦ 2 * inner ℝ b (w - c))
        ((2 : ℝ) • (innerSL ℝ b).comp (ContinuousLinearMap.id ℝ (Cn n))) z :=
      (((innerSL ℝ b).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const c)).const_mul 2)
    rw [← h4, funext fun w ↦ h1 w b, h5.fderiv]
    simp
  rw [levi, h3, h3, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_smul,
    Complex.norm_I, one_mul]
  ring

variable {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Cn n) X]
  [IsManifold 𝓘(ℂ, Cn n) ∞ X]

/-- A finite cover of `X` by Weierstrass polydiscs of `σ`, with frames of the two bundles. -/
structure DiscCover (m : ℕ) (L A : HermitianLineBundle n X) (σ : A.ι → X → ℂ) where
  /-- The number of polydiscs. -/
  M : ℕ
  /-- The polydiscs. -/
  P : Fin M → Disc n m X
  /-- The frame of `L`. -/
  iL : Fin M → L.ι
  /-- The frame of `A`. -/
  iA : Fin M → A.ι
  fits : ∀ l, (P l).Fits (σ (iA l)) (L.U (iL l) ∩ A.U (iA l))
  R_pos : ∀ l, 0 < (P l).R
  cover : ∀ x, ∃ l, x ∈ (P l).dom ((P l).R / 2)

namespace DiscCover

variable {L A : HermitianLineBundle n X} {σ : A.ι → X → ℂ} (C : DiscCover m L A σ)

/-- The open set of the frames of the polydisc `l`. -/
def Ω (l : Fin C.M) : Set X := L.U (C.iL l) ∩ A.U (C.iA l)

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- The set where the two frames are defined is open. -/
theorem isOpen_Ω (l : Fin C.M) : IsOpen (C.Ω l) := (L.isOpen_U _).inter (A.isOpen_U _)

/-- The half polydisc. -/
def D (l : Fin C.M) : Set X := (C.P l).dom ((C.P l).R / 2)

/-- The compact image of the large ball of the chart. -/
def B (l : Fin C.M) : Set X := (C.P l).e.symm '' closedBall (C.P l).c (4 * (C.P l).ρ)

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- The image of the big ball is compact. -/
theorem isCompact_B (l : Fin C.M) : IsCompact (C.B l) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    ((C.P l).e.continuousOn_symm.mono (C.fits l).sub)

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- The frames are defined on the image of the big ball. -/
theorem B_subset (l : Fin C.M) : C.B l ⊆ C.Ω l := by
  rintro _ ⟨z, hz, rfl⟩
  exact (C.fits l).symm_mem z hz

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- The half polydisc lies in the image of the big ball. -/
theorem D_subset_B (l : Fin C.M) : C.D l ⊆ C.B l :=
  (C.fits l).dom_subset_image (by linarith [C.R_pos l])

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- The frames are defined on the half polydisc. -/
theorem D_subset (l : Fin C.M) : C.D l ⊆ C.Ω l := (C.D_subset_B l).trans (C.B_subset l)

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- Bound for the transition functions between the frames of the polydiscs. -/
theorem exists_bound_g : ∃ G : ℝ, 1 ≤ G ∧ ∀ l l', ∀ x ∈ C.B l, x ∈ C.B l' →
    ‖L.g (C.iL l) (C.iL l') x‖ ≤ G ∧ ‖A.g (C.iA l) (C.iA l') x‖ ≤ G := by
  have h : ∀ l l', ∃ G : ℝ, ∀ x ∈ C.B l ∩ C.B l',
      ‖L.g (C.iL l) (C.iL l') x‖ ≤ G ∧ ‖A.g (C.iA l) (C.iA l') x‖ ≤ G := by
    intro l l'
    have hK := (C.isCompact_B l).inter (C.isCompact_B l')
    obtain ⟨G1, h1⟩ := hK.exists_bound_of_continuousOn
      (f := L.g (C.iL l) (C.iL l')) ((L.mdifferentiableOn_g _ _).continuousOn.mono
        (inter_subset_inter ((C.B_subset l).trans inter_subset_left)
          ((C.B_subset l').trans inter_subset_left)))
    obtain ⟨G2, h2⟩ := hK.exists_bound_of_continuousOn
      (f := A.g (C.iA l) (C.iA l')) ((A.mdifferentiableOn_g _ _).continuousOn.mono
        (inter_subset_inter ((C.B_subset l).trans inter_subset_right)
          ((C.B_subset l').trans inter_subset_right)))
    exact ⟨max G1 G2, fun x hx ↦
      ⟨(h1 x hx).trans (le_max_left _ _), (h2 x hx).trans (le_max_right _ _)⟩⟩
  choose G hG using h
  refine ⟨1 + ∑ l, ∑ l', |G l l'|, le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    fun l l' x hx hx' ↦ ?_⟩
  have hle : G l l' ≤ 1 + ∑ l, ∑ l', |G l l'| := by
    have h1 := Finset.single_le_sum (f := fun l' ↦ |G l l'|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ l')
    have h2 := Finset.single_le_sum (f := fun l ↦ ∑ l', |G l l'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)
    linarith [le_abs_self (G l l')]
  exact ⟨(hG l l' x ⟨hx, hx'⟩).1.trans hle, (hG l l' x ⟨hx, hx'⟩).2.trans hle⟩

/-- The factor that carries a local quotient from the frames of `l'` to those of `l`. -/
def trans (k : ℕ) (l l' : Fin C.M) (x : X) : ℂ :=
  L.g (C.iL l) (C.iL l') x ^ k * A.g (C.iA l') (C.iA l) x

/-- The transition function of `Lᵏ ⊗ Aᵐ⁰`. -/
def gE (k m₀ : ℕ) (l l' : Fin C.M) (x : X) : ℂ :=
  L.g (C.iL l) (C.iL l') x ^ k * A.g (C.iA l) (C.iA l') x ^ m₀

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- The change of frames of `s - q σ`. -/
theorem sub_trans_mul {k m₀ : ℕ} (hσ : σ ∈ (A.pow (m₀ + 1)).sections)
    {s : L.ι × A.ι → X → ℂ} (hs : s ∈ ((L.pow k).tensor (A.pow m₀)).sections) {l l' : Fin C.M}
    {x : X} (hx : x ∈ C.Ω l) (hx' : x ∈ C.Ω l') (c : ℂ) :
    s (C.iL l, C.iA l) x - c * C.trans k l l' x * σ (C.iA l) x =
      C.gE k m₀ l l' x * (s (C.iL l', C.iA l') x - c * σ (C.iA l') x) := by
  have h1 := hs.2.1 (C.iL l, C.iA l) (C.iL l', C.iA l') x ⟨hx, hx'⟩
  change s (C.iL l, C.iA l) x = C.gE k m₀ l l' x * s (C.iL l', C.iA l') x at h1
  have h2 : σ (C.iA l) x = A.g (C.iA l) (C.iA l') x ^ (m₀ + 1) * σ (C.iA l') x :=
    hσ.2.1 (C.iA l) (C.iA l') x ⟨hx.2, hx'.2⟩
  have h3 : A.g (C.iA l') (C.iA l) x * A.g (C.iA l) (C.iA l') x = 1 := by
    rw [A.g_mul _ _ _ x ⟨⟨hx'.2, hx.2⟩, hx'.2⟩, A.g_self _ x hx'.2]
  rw [h1, h2, trans, gE]
  linear_combination (-(c * L.g (C.iL l) (C.iL l') x ^ k * A.g (C.iA l) (C.iA l') x ^ m₀ *
    σ (C.iA l') x)) * h3

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- The cocycle relation of the factors. -/
theorem trans_mul_trans (k : ℕ) {l₀ l₁ l₂ : Fin C.M} {x : X} (h0 : x ∈ C.Ω l₀)
    (h1 : x ∈ C.Ω l₁) (h2 : x ∈ C.Ω l₂) :
    C.trans k l₀ l₁ x * C.trans k l₁ l₂ x = C.trans k l₀ l₂ x := by
  have e1 := L.g_mul (C.iL l₀) (C.iL l₁) (C.iL l₂) x ⟨⟨h0.1, h1.1⟩, h2.1⟩
  have e2 := A.g_mul (C.iA l₂) (C.iA l₁) (C.iA l₀) x ⟨⟨h2.2, h1.2⟩, h0.2⟩
  rw [trans, trans, trans, ← e1, ← e2, mul_pow]
  ring

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- The transition functions between the frames are holomorphic. -/
theorem mdifferentiableOn_trans (k : ℕ) (l l' : Fin C.M) :
    MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ) (C.trans k l l') (C.Ω l ∩ C.Ω l') := by
  have h1 : C.Ω l ∩ C.Ω l' ⊆ L.U (C.iL l) ∩ L.U (C.iL l') := fun x hx ↦ ⟨hx.1.1, hx.2.1⟩
  have h2 : C.Ω l ∩ C.Ω l' ⊆ A.U (C.iA l') ∩ A.U (C.iA l) := fun x hx ↦ ⟨hx.2.2, hx.1.2⟩
  exact (((L.mdifferentiableOn_g _ _).mono h1).pow k).mul ((A.mdifferentiableOn_g _ _).mono h2)

end DiscCover

private theorem norm_conjWirtingerDeriv_le {f : Cn n → ℂ} {z : Cn n} :
    ‖conjWirtingerDeriv f z‖ ≤ ‖fderiv ℝ f z‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦
    norm_conjWirtingerDeriv_apply_le _ _ v

/-- The `∂̄` of a patched function `∑ χ_l F_l`, when `∑ χ_l = 1`. -/
theorem norm_conjWirtingerDeriv_patch_le {M : ℕ} {χ F : Fin M → Cn n → ℂ} {z : Cn n}
    (l₀ : Fin M) (hsum : ∀ᶠ w in 𝓝 z, ∑ l, χ l w = 1)
    (hF₀ : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (F l₀) w) {E Q : ℝ} (hE : 0 ≤ E) (hQ : 0 ≤ Q)
    (h : ∀ l, χ l =ᶠ[𝓝 z] 0 ∨ (DifferentiableAt ℝ (χ l) z ∧ ‖fderiv ℝ (χ l) z‖ ≤ E ∧
      (∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (F l) w) ∧ ‖F l z - F l₀ z‖ ≤ Q)) :
    ‖conjWirtingerDeriv (fun w ↦ ∑ l, χ l w * F l w) z‖ ≤ M * (Q * E) := by
  have heq : (fun w ↦ ∑ l, χ l w * F l w) =ᶠ[𝓝 z]
      fun w ↦ F l₀ w + ∑ l, χ l w • (F l w - F l₀ w) := by
    filter_upwards [hsum] with w hw
    simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw]
    ring
  have hT : ∀ l, DifferentiableAt ℝ (fun w ↦ χ l w • (F l w - F l₀ w)) z ∧
      ‖conjWirtingerDeriv (fun w ↦ χ l w • (F l w - F l₀ w)) z‖ ≤ Q * E := by
    intro l
    rcases h l with h0 | ⟨hχ, hχE, hFl, hQl⟩
    · have h0' : (fun w ↦ χ l w • (F l w - F l₀ w)) =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [h0] with w hw
        rw [hw, Pi.zero_apply, zero_smul]
      refine ⟨(differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq h0', ?_⟩
      rw [h0'.conjWirtingerDeriv_eq,
        (differentiableAt_const (0 : ℂ)).conjWirtingerDeriv_eq_zero, norm_zero]
      positivity
    · have hg : DifferentiableAt ℂ (fun w ↦ F l w - F l₀ w) z :=
        hFl.self_of_nhds.sub hF₀.self_of_nhds
      have hg' : DifferentiableAt ℝ (fun w ↦ F l w - F l₀ w) z := hg.restrictScalars ℝ
      refine ⟨hχ.smul hg', ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_⟩
      rw [conjWirtingerDeriv_smul_apply hχ hg', hg.conjWirtingerDeriv_eq_zero, zero_apply,
        smul_zero, zero_add, norm_smul]
      refine (mul_le_mul ((norm_conjWirtingerDeriv_apply_le _ _ v).trans
        (mul_le_mul_of_nonneg_right hχE (norm_nonneg v))) hQl (norm_nonneg _)
        (by positivity)).trans (le_of_eq (by ring))
  rw [heq.conjWirtingerDeriv_eq]
  have h0 : DifferentiableAt ℝ (F l₀) z := hF₀.self_of_nhds.restrictScalars ℝ
  have hsumd : DifferentiableAt ℝ (fun w ↦ ∑ l, χ l w • (F l w - F l₀ w)) z :=
    DifferentiableAt.fun_sum fun l _ ↦ (hT l).1
  rw [conjWirtingerDeriv_fun_add h0 hsumd, hF₀.self_of_nhds.conjWirtingerDeriv_eq_zero, zero_add]
  have hs : conjWirtingerDeriv (fun w ↦ ∑ l, χ l w • (F l w - F l₀ w)) z =
      ∑ l, conjWirtingerDeriv (fun w ↦ χ l w • (F l w - F l₀ w)) z := by
    ext v
    rw [sum_apply]
    simp only [conjWirtingerDeriv_apply_eq_complexAntilinearPartL,
      fderiv_fun_sum (u := Finset.univ) fun l _ ↦ (hT l).1, map_sum, sum_apply]
  rw [hs]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ ↦ (hT l).2).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- From `L²` to `sup` for a holomorphic function on a ball. -/
theorem exists_norm_le_of_integral_le (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Cn n) (f : Cn n → ℂ), DifferentiableOn ℂ f (ball a r) →
      ∀ I : ℝ, 0 ≤ I → ∫ z in ball a (r / 2), ‖f z‖ ^ 2 ≤ I ^ 2 → ‖f a‖ ≤ C * I := by
  obtain ⟨C, hC, h⟩ := norm_rpow_le_of_holomorphic n 0 r 2 hr one_le_two
  refine ⟨√(C / (r / 2) ^ (2 * n)), by positivity, fun a f hf I hI hint ↦ ?_⟩
  have hφ : ∀ z ∈ ball a r, ‖fderiv ℝ (fderiv ℝ (0 : Cn n → ℝ)) z‖ ≤ 0 := fun z _ ↦ by
    simp only [fderiv_zero, Pi.zero_apply]
    exact (ContinuousLinearMap.opNorm_zero).le
  have := h 0 a contDiffOn_const hφ 1 le_rfl f hf (r / 2) (by positivity) (by simp)
  simp only [Pi.zero_apply, mul_zero, zero_div, Real.exp_zero, mul_one, Real.rpow_two] at this
  have h2 : ‖f a‖ ^ 2 ≤ C / (r / 2) ^ (2 * n) * I ^ 2 :=
    this.trans (mul_le_mul_of_nonneg_left hint (by positivity))
  have h3 := Real.sqrt_le_sqrt h2
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_sq hI] at h3

end FM
