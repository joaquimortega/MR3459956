/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Big.TwoStep
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Extend
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# The quadratic model of a weight

At each point, a weight with positive Levi form is, up to the real part of a holomorphic
polynomial of degree two, comparable to `‖w‖²`, uniformly on compact sets.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module TauCeti
open scoped ContDiff Topology ComplexConjugate

namespace FM

variable {n : ℕ}

/-- There is a holomorphic polynomial of degree two with a prescribed differential and prescribed
pluriharmonic second order part. -/
theorem exists_holomorphic_quadratic (ℓ : Cn n →L[ℝ] ℝ) (B : Cn n →L[ℝ] Cn n →L[ℝ] ℝ)
    (hB : ∀ v w, B v w = B w v) :
    ∃ h : Cn n → ℂ, Differentiable ℂ h ∧ ∀ w, 2 * (h w).re =
      ℓ w + (B w w - B (Complex.I • w) (Complex.I • w)) / 4 := by
  have hI : ∀ w : Cn n, Complex.I • Complex.I • w = -w := fun w ↦ by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hre : ∀ (r : ℝ) (w : Cn n), (r : ℂ) • w = r • w := fun r w ↦
    RCLike.real_smul_eq_coe_smul (K := ℂ) r w |>.symm
  -- the bilinear form
  set q : Cn n → Cn n → ℂ := fun u v ↦ ((B u v : ℂ) - B (Complex.I • u) (Complex.I • v) -
    Complex.I * (B (Complex.I • u) v + B u (Complex.I • v))) / 4 with hq
  have hsymm : ∀ u v, q u v = q v u := fun u v ↦ by
    simp only [hq]
    rw [hB u v, hB (Complex.I • u) (Complex.I • v), hB (Complex.I • u) v,
      hB u (Complex.I • v), add_comm (B v (Complex.I • u) : ℂ)]
  have hadd : ∀ u u' v, q (u + u') v = q u v + q u' v := fun u u' v ↦ by
    simp only [hq, smul_add, map_add, add_apply, Complex.ofReal_add]
    ring
  have hreal : ∀ (r : ℝ) u v, q (r • u) v = r * q u v := fun r u v ↦ by
    have : Complex.I • r • u = r • Complex.I • u := smul_comm _ _ _
    simp only [hq, this, map_smul, smul_apply, smul_eq_mul,
      Complex.ofReal_mul]
    ring
  have hIq : ∀ u v, q (Complex.I • u) v = Complex.I * q u v := fun u v ↦ by
    simp only [hq, hI, map_neg, neg_apply, Complex.ofReal_neg]
    linear_combination ((B u (Complex.I • v) : ℂ) + B (Complex.I • u) v) / 4 * Complex.I_sq
  have hsmul : ∀ (c : ℂ) u v, q (c • u) v = c * q u v := fun c u v ↦ by
    have : c • u = c.re • u + c.im • Complex.I • u := by
      conv_lhs => rw [← Complex.re_add_im c]
      rw [add_smul, mul_smul, hre, hre]
    rw [this, hadd, hreal, hreal, hIq]
    conv_rhs => rw [← Complex.re_add_im c]
    ring
  let Q : Cn n →ₗ[ℂ] Cn n →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ q hadd
    (fun c u v ↦ hsmul c u v)
    (fun u v v' ↦ by rw [hsymm, hadd, hsymm v, hsymm v'])
    (fun c u v ↦ by rw [hsymm, hsmul, hsymm, smul_eq_mul])
  let Q' : Cn n →L[ℂ] Cn n →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := Cn n) (F' := ℂ)).toLinearMap.comp Q)
  set L : Cn n →L[ℂ] ℂ := StrongDual.extendRCLike ℓ with hL
  refine ⟨fun w ↦ (L w + Q' w w) / 2, ?_, fun w ↦ ?_⟩
  · fun_prop
  have hQ : Q' w w = q w w := rfl
  have hLre : (L w).re = ℓ w := by
    rw [hL, StrongDual.extendRCLike_apply]
    simp
  have hqre : (q w w).re = (B w w - B (Complex.I • w) (Complex.I • w)) / 4 := by
    simp [hq]
  change 2 * ((L w + Q' w w) / 2).re = _
  rw [hQ, Complex.div_ofNat_re, Complex.add_re, hLre, hqre]
  ring

/-- Second order Taylor estimate on a ball, from the oscillation of the second derivative. -/
theorem abs_sub_taylor_le {ψ : Cn n → ℝ} {y w : Cn n} {M : ℝ}
    (hψ : ∀ z ∈ closedBall y ‖w‖, ContDiffAt ℝ 2 ψ z)
    (hM : ∀ z ∈ closedBall y ‖w‖, ‖fderiv ℝ (fderiv ℝ ψ) z - fderiv ℝ (fderiv ℝ ψ) y‖ ≤ M) :
    |ψ (y + w) - ψ y - fderiv ℝ ψ y w - fderiv ℝ (fderiv ℝ ψ) y w w / 2| ≤ M * ‖w‖ ^ 2 := by
  set B := fderiv ℝ (fderiv ℝ ψ) y with hB
  have hy : y ∈ closedBall y ‖w‖ := mem_closedBall_self (norm_nonneg _)
  have hyw : y + w ∈ closedBall y ‖w‖ := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left]
  have hsymm : ∀ u v, B u v = B v u := (hψ y hy).isSymmSndFDerivAt (by simp)
  have hM0 : 0 ≤ M := by
    have h := hM y hy
    rwa [← hB, sub_self, ContinuousLinearMap.opNorm_zero] at h
  have hsub : ∀ z : Cn n, HasFDerivAt (fun z ↦ z - y) (ContinuousLinearMap.id ℝ (Cn n)) z :=
    fun z ↦ (hasFDerivAt_id z).sub_const y
  set g : Cn n → ℝ := fun z ↦ ψ z - fderiv ℝ ψ y (z - y) - B (z - y) (z - y) / 2 with hg
  set g' : Cn n → Cn n →L[ℝ] ℝ := fun z ↦ fderiv ℝ ψ z - fderiv ℝ ψ y - B (z - y) with hg'
  have hgd : ∀ z ∈ closedBall y ‖w‖, HasFDerivAt g (g' z) z := by
    intro z hz
    have h1 := ((hψ z hz).differentiableAt two_ne_zero).hasFDerivAt
    have h2 : HasFDerivAt (fun z ↦ fderiv ℝ ψ y (z - y)) (fderiv ℝ ψ y) z := by
      have := (fderiv ℝ ψ y).hasFDerivAt.comp z (hsub z)
      rwa [ContinuousLinearMap.comp_id] at this
    have h3 : HasFDerivAt (fun z ↦ B (z - y) (z - y) / 2) (B (z - y)) z := by
      have h4 : HasFDerivAt (fun z ↦ B (z - y)) B z := by
        have := B.hasFDerivAt.comp z (hsub z)
        rwa [ContinuousLinearMap.comp_id] at this
      have h5 := (h4.clm_apply (hsub z)).mul_const (2⁻¹ : ℝ)
      simp only [← div_eq_mul_inv] at h5
      refine h5.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [smul_apply, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.flip_apply, smul_eq_mul, hsymm v]
      ring
    exact (h1.sub h2).sub h3
  have hg'b : ∀ z ∈ closedBall y ‖w‖, ‖g' z‖ ≤ M * ‖w‖ := by
    intro z hz
    have hd : ∀ u ∈ closedBall y ‖w‖,
        HasFDerivAt g' (fderiv ℝ (fderiv ℝ ψ) u - B) u := by
      intro u hu
      have h1 : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) u) u :=
        (((hψ u hu).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
      have h4 : HasFDerivAt (fun z ↦ B (z - y)) B u := by
        have := B.hasFDerivAt.comp u (hsub u)
        rwa [ContinuousLinearMap.comp_id] at this
      exact (h1.sub_const _).sub h4
    have h := (convex_closedBall y ‖w‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun u hu ↦ (hd u hu).hasFDerivWithinAt) hM hy hz
    have h0 : g' y = 0 := by simp [hg']
    rw [h0, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hz) hM0)
  have h := (convex_closedBall y ‖w‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun u hu ↦ (hgd u hu).hasFDerivWithinAt) hg'b hy hyw
  rw [add_sub_cancel_left, Real.norm_eq_abs] at h
  have he : g (y + w) - g y =
      ψ (y + w) - ψ y - fderiv ℝ ψ y w - B w w / 2 := by
    simp only [hg, add_sub_cancel_left, sub_self, map_zero, zero_div, sub_zero]
    ring
  rw [he] at h
  exact h.trans_eq (by ring)

/-- **The quadratic model.** Uniformly for the centres in a compact ball, the weight minus twice
the real part of a holomorphic polynomial is comparable to `‖w‖²`. -/
theorem exists_quadratic_model {ψ : Cn n → ℝ} {W : Set (Cn n)} (hW : IsOpen W)
    (hψ : ContDiffOn ℝ ∞ ψ W) {c : Cn n} {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hsub : closedBall c r ⊆ W) (hL : ∀ z ∈ closedBall c r, ∀ v, b * ‖v‖ ^ 2 ≤ levi ψ z v) :
    ∃ B' δ : ℝ, 0 ≤ B' ∧ 0 < δ ∧ δ ≤ r / 2 ∧ ∀ y ∈ closedBall c (r / 2),
      ∃ h : Cn n → ℂ, Differentiable ℂ h ∧ ∀ w : Cn n, ‖w‖ ≤ δ →
        b / 2 * ‖w‖ ^ 2 ≤ ψ (y + w) - ψ y - 2 * (h w).re ∧
          ψ (y + w) - ψ y - 2 * (h w).re ≤ B' * ‖w‖ ^ 2 := by
  have h2 : ContDiffOn ℝ 2 ψ W := hψ.of_le (by exact WithTop.coe_le_coe.2 le_top)
  have h3 : ContinuousOn (fderiv ℝ (fderiv ℝ ψ)) (closedBall c r) :=
    ((h2.fderiv_of_isOpen (m := 1) hW le_rfl).continuousOn_fderiv_of_isOpen hW le_rfl).mono hsub
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn
    (E := Cn n →L[ℝ] Cn n →L[ℝ] ℝ) (isCompact_closedBall c r) h3
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c (mem_closedBall_self hr.le))
  have h4 : UniformContinuousOn (β := Cn n →L[ℝ] Cn n →L[ℝ] ℝ) (fderiv ℝ (fderiv ℝ ψ))
      (closedBall c r) :=
    IsCompact.uniformContinuousOn_of_continuous (β := Cn n →L[ℝ] Cn n →L[ℝ] ℝ)
      (isCompact_closedBall c r) h3
  obtain ⟨δ₀, hδ₀, hδ⟩ := (Metric.uniformContinuousOn_iff_le
    (β := Cn n →L[ℝ] Cn n →L[ℝ] ℝ)).1 h4 (b / 2) (half_pos hb)
  refine ⟨M + b / 2, min δ₀ (r / 2), by positivity, lt_min hδ₀ (half_pos hr), min_le_right _ _,
    fun y hy ↦ ?_⟩
  have hyr : y ∈ closedBall c r := closedBall_subset_closedBall (by linarith) hy
  set B := fderiv ℝ (fderiv ℝ ψ) y with hB
  have hyat : ContDiffAt ℝ 2 ψ y := h2.contDiffAt (hW.mem_nhds (hsub hyr))
  obtain ⟨h, hh, hre⟩ := exists_holomorphic_quadratic (fderiv ℝ ψ y) B
    (hyat.isSymmSndFDerivAt (by simp))
  refine ⟨h, hh, fun w hw ↦ ?_⟩
  have hin : ∀ z ∈ closedBall y ‖w‖, z ∈ closedBall c r := fun z hz ↦ by
    rw [mem_closedBall] at hz hy ⊢
    have := hw.trans (min_le_right _ _)
    linarith [dist_triangle z y c]
  have ht := abs_sub_taylor_le (ψ := ψ) (y := y) (w := w) (M := b / 2)
    (fun z hz ↦ h2.contDiffAt (hW.mem_nhds (hsub (hin z hz)))) fun z hz ↦ by
      have := hδ z (hin z hz) y hyr ((mem_closedBall.1 hz).trans (hw.trans (min_le_left _ _)))
      rwa [dist_eq_norm (E := Cn n →L[ℝ] Cn n →L[ℝ] ℝ)] at this
  have hlev : levi ψ y w = (B w w + B (Complex.I • w) (Complex.I • w)) / 4 := rfl
  have hup : levi ψ y w ≤ M / 2 * ‖w‖ ^ 2 := by
    have hb1 : ∀ v : Cn n, B v v ≤ M * ‖v‖ ^ 2 := fun v ↦ by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs, sq, ← mul_assoc]
      exact (B.le_opNorm₂ v v).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hM y hyr) (norm_nonneg _)) (norm_nonneg _))
    have hI : ‖Complex.I • w‖ = ‖w‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    have h4 := hb1 (Complex.I • w)
    rw [hI] at h4
    rw [hlev]
    linarith [hb1 w]
  have hlo := hL y hyr w
  have hkey : ψ (y + w) - ψ y - 2 * (h w).re =
      (ψ (y + w) - ψ y - fderiv ℝ ψ y w - B w w / 2) + levi ψ y w := by
    rw [hre w, hlev]
    ring
  rw [← hB] at ht
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  rw [hkey]
  constructor <;> nlinarith

end FM
