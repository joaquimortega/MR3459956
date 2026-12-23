/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Big.Model
public import FeketeManifolds.Geometry.Big.Siegel
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# The lower bound of the dimension of the sections

Near a point where `L` is positive there are `≍ kⁿ` peak functions with disjoint supports. The
two-step correction and an orthogonality argument show that the dimension of the sections of
`Lᵏ ⊗ Aᵐ⁰` is at least `c kⁿ`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module TauCeti
open scoped ContDiff Topology ComplexConjugate ENNReal Manifold

namespace FM

variable {n : ℕ}

/-- The squared norm of a sum with at most one nonzero term. -/
theorem norm_sq_sum_of_subsingleton {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (a : ι → E) (h : ∀ i j, a i ≠ 0 → a j ≠ 0 → i = j) :
    ‖∑ i, a i‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
  classical
  by_cases h0 : ∀ i, a i = 0
  · simp [h0]
  push Not at h0
  obtain ⟨i, hi⟩ := h0
  have hz : ∀ j, j ≠ i → a j = 0 := fun j hj ↦ by_contra fun hj0 ↦ hj (h j i hj0 hi)
  rw [Fintype.sum_eq_single i hz, Fintype.sum_eq_single i fun j hj ↦ by
    rw [hz j hj, norm_zero, zero_pow two_ne_zero]]

/-- The volume of a ball of `ℂⁿ`. -/
theorem volumeReal_ball_Cn (y : Cn n) {s : ℝ} (hs : 0 < s) :
    volume.real (ball y s) = volume.real (ball (0 : Cn n) 1) * s ^ (2 * n) := by
  have hf : finrank ℝ (Cn n) = 2 * n := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  rw [measureReal_def, measureReal_def, Measure.addHaar_ball_of_pos volume y hs, hf,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hs.le _), mul_comm]

/-- The peak function at `y`: a cut-off at scale `R / √k` of the exponential of the quadratic
model. -/
def peak (θ : Cn n → ℝ) (h : Cn n → ℂ) (p : ℝ) (y : Cn n) (R : ℝ) (k : ℕ) (z : Cn n) : ℂ :=
  θ ((Real.sqrt k / R) • (z - y)) * Complex.exp (k * h (z - y) + k * p / 2)

/-- `∂̄` of a rescaled and translated function. -/
theorem conjWirtingerDeriv_comp_smul_sub {θ : Cn n → ℝ} (hθ : ContDiff ℝ ∞ θ) (t : ℝ)
    (y z v : Cn n) :
    conjWirtingerDeriv (fun x ↦ (θ (t • (x - y)) : ℂ)) z v =
      t • conjWirtingerDeriv (fun w ↦ (θ w : ℂ)) (t • (z - y)) v := by
  have hθd : DifferentiableAt ℝ (fun w ↦ (θ w : ℂ)) (t • (z - y)) :=
    (Complex.ofRealCLM.contDiff.comp hθ).contDiffAt.differentiableAt (by simp)
  have had : HasFDerivAt (fun x : Cn n ↦ t • (x - y))
      (t • ContinuousLinearMap.id ℝ (Cn n)) z :=
    ((hasFDerivAt_id z).sub_const y).const_smul t
  have h1 := (hθd.hasFDerivAt.comp z had).fderiv
  rw [Function.comp_def] at h1
  simp only [conjWirtingerDeriv_apply, h1, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_comm Complex.I t]
  simp only [Complex.real_smul, smul_eq_mul]
  ring

/-- The estimates of a peak function. -/
theorem peak_estimates {θ : Cn n → ℝ} {h : Cn n → ℂ} {p R M₀ : ℝ} {y : Cn n} {k : ℕ}
    (hθ : ContDiff ℝ ∞ θ)
    (hθ1 : ∀ z ∈ closedBall (0 : Cn n) (2 / 9), θ z = 1)
    (hθs : tsupport θ ⊆ closedBall 0 (1 / 3))
    (hθM : ∀ z, ‖conjWirtingerDeriv (fun w ↦ (θ w : ℂ)) z‖ ≤ M₀)
    (hθ0 : ∀ z ∈ closedBall (0 : Cn n) (2 / 9), conjWirtingerDeriv (fun w ↦ (θ w : ℂ)) z = 0)
    (hh : Differentiable ℂ h) (hR : 0 < R) (hk : 1 ≤ k) :
    ContDiff ℝ ∞ (peak θ h p y R k) ∧
      tsupport (peak θ h p y R k) ⊆ closedBall y (R / (3 * Real.sqrt k)) ∧
      (∀ z, ‖z - y‖ ≤ 2 * R / (9 * Real.sqrt k) →
        ‖peak θ h p y R k z‖ ^ 2 = Real.exp (2 * k * (h (z - y)).re + k * p)) ∧
      (∀ z, ‖conjWirtingerDeriv (peak θ h p y R k) z‖ ^ 2 ≤
        (M₀ * (Real.sqrt k / R)) ^ 2 * Real.exp (2 * k * (h (z - y)).re + k * p)) ∧
      (∀ z, ‖z - y‖ ≤ 2 * R / (9 * Real.sqrt k) →
        conjWirtingerDeriv (peak θ h p y R k) z = 0) ∧
      ∀ z, R / (3 * Real.sqrt k) < ‖z - y‖ →
        conjWirtingerDeriv (peak θ h p y R k) z = 0 := by
  set t : ℝ := Real.sqrt k / R with ht
  have hk0 : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have ht0 : 0 < t := div_pos hk0 hR
  set E : Cn n → ℂ := fun z ↦ Complex.exp (k * h (z - y) + k * p / 2) with hE
  have hEd : Differentiable ℂ E := by
    have := hh.comp ((differentiable_id (𝕜 := ℂ)).sub_const y)
    exact ((this.const_mul _).add_const _).cexp
  have hEc : ContDiff ℝ ∞ E := by
    have hc : ContDiff ℂ ∞ E := contDiffOn_univ.1 ((hEd.differentiableOn
      |>.analyticOnNhd_of_finiteDimensional isOpen_univ).contDiffOn uniqueDiffOn_univ)
    exact hc.restrict_scalars ℝ
  have hEn : ∀ z, ‖E z‖ ^ 2 = Real.exp (2 * k * (h (z - y)).re + k * p) := fun z ↦ by
    rw [hE, Complex.norm_exp, ← Real.exp_natCast_mul]
    congr 1
    simp [Complex.add_re, Complex.mul_re]
    ring
  set a : Cn n → Cn n := fun z ↦ t • (z - y) with ha
  have hac : ContDiff ℝ ∞ a := (contDiff_id.sub contDiff_const).const_smul t
  set χ : Cn n → ℂ := fun z ↦ (θ (a z) : ℂ)
  have hχc : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp (hθ.comp hac)
  have hpk : peak θ h p y R k = fun z ↦ E z • χ z := by
    funext z
    rw [peak, smul_eq_mul, mul_comm]
  have hnorm : ∀ z, ‖a z‖ = t * ‖z - y‖ := fun z ↦ by
    rw [ha, norm_smul, Real.norm_of_nonneg ht0.le]
  have hsmall : ∀ z, ‖z - y‖ ≤ 2 * R / (9 * Real.sqrt k) → a z ∈ closedBall (0 : Cn n) (2 / 9) := by
    intro z hz
    rw [mem_closedBall_zero_iff, hnorm]
    refine (mul_le_mul_of_nonneg_left hz ht0.le).trans_eq ?_
    rw [ht]
    field_simp
  have hbig : ∀ z, R / (3 * Real.sqrt k) < ‖z - y‖ → a z ∉ tsupport θ := by
    intro z hz hm
    have h1 := mem_closedBall_zero_iff.1 (hθs hm)
    rw [hnorm] at h1
    have h2 := mul_lt_mul_of_pos_left hz ht0
    have h3 : t * (R / (3 * Real.sqrt k)) = 1 / 3 := by
      rw [ht]
      field_simp
    linarith
  have hsupp : tsupport (peak θ h p y R k) ⊆ closedBall y (R / (3 * Real.sqrt k)) := by
    refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
    rw [mem_closedBall_iff_norm]
    by_contra hlt
    refine hz ?_
    rw [peak, ← ht, show t • (z - y) = a z from rfl,
      image_eq_zero_of_notMem_tsupport (hbig z (not_le.1 hlt)), Complex.ofReal_zero, zero_mul]
  -- the derivative of the cut-off
  have hD : ∀ z, conjWirtingerDeriv (peak θ h p y R k) z = E z • conjWirtingerDeriv χ z := by
    intro z
    have hχd : DifferentiableAt ℝ χ z := hχc.contDiffAt.differentiableAt (by simp)
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [hpk, conjWirtingerDeriv_smul_apply ((hEd z).restrictScalars ℝ) hχd,
      (hEd z).conjWirtingerDeriv_eq_zero, zero_apply, zero_smul, add_zero, smul_apply]
  have hχD : ∀ z v, conjWirtingerDeriv χ z v =
      t • conjWirtingerDeriv (fun w ↦ (θ w : ℂ)) (a z) v := fun z v ↦
    conjWirtingerDeriv_comp_smul_sub hθ t y z v
  refine ⟨hpk ▸ hEc.smul hχc, hsupp, fun z hz ↦ ?_, fun z ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have h1 : peak θ h p y R k z = E z := by
      rw [peak, ← ht, show t • (z - y) = a z from rfl, hθ1 _ (hsmall z hz), Complex.ofReal_one,
        one_mul]
    rw [h1, hEn]
  · have hM0 : 0 ≤ M₀ := (norm_nonneg _).trans (hθM 0)
    have hle : ‖conjWirtingerDeriv χ z‖ ≤ M₀ * t := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      rw [hχD, norm_smul, Real.norm_of_nonneg ht0.le, mul_comm M₀, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hθM _) (norm_nonneg _))) ht0.le
    rw [hD, norm_smul, mul_pow, hEn, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle 2) (Real.exp_nonneg _)
  · have h0 : conjWirtingerDeriv χ z = 0 := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      rw [hχD, hθ0 _ (hsmall z hz), zero_apply, smul_zero]
    rw [hD, h0, smul_zero]
  · exact conjWirtingerDeriv_of_notMem_tsupport fun hm ↦
      hz.not_ge (mem_closedBall_iff_norm.1 (hsupp hm))

namespace Spot

variable {X : Type*} [MetricSpace X] [ChartedSpace (Cn n) X] [MeasurableSpace X]
  {V : Measure X} {L A : HermitianLineBundle n X} (S : Spot L A V)

/-- The data of the peak functions of a spot: cut-off, quadratic model and constants. -/
structure Peaks where
  /-- The cut-off. -/
  θ : Cn n → ℝ
  θ_smooth : ContDiff ℝ ∞ θ
  θ_mem : ∀ z, 0 ≤ θ z ∧ θ z ≤ 1
  θ_one : ∀ z ∈ closedBall (0 : Cn n) (2 / 9), θ z = 1
  θ_supp : tsupport θ ⊆ closedBall 0 (1 / 3)
  /-- The bound of `∂̄θ`. -/
  M₀ : ℝ
  le_M₀ : ∀ z, ‖conjWirtingerDeriv (fun w ↦ (θ w : ℂ)) z‖ ≤ M₀
  dθ_zero : ∀ z ∈ closedBall (0 : Cn n) (2 / 9), conjWirtingerDeriv (fun w ↦ (θ w : ℂ)) z = 0
  /-- The upper constant of the quadratic model. -/
  B : ℝ
  B_nonneg : 0 ≤ B
  /-- The radius of the quadratic model. -/
  δ : ℝ
  δ_pos : 0 < δ
  δ_le : δ ≤ S.r / 2
  /-- The quadratic model. -/
  h : Cn n → Cn n → ℂ
  h_diff : ∀ y ∈ closedBall S.c (S.r / 2), Differentiable ℂ (h y)
  model : ∀ y ∈ closedBall S.c (S.r / 2), ∀ w : Cn n, ‖w‖ ≤ δ →
    S.b / 2 * ‖w‖ ^ 2 ≤ L.φ S.i₀.1 (S.e.symm (y + w)) - L.φ S.i₀.1 (S.e.symm y) -
        2 * (h y w).re ∧
      L.φ S.i₀.1 (S.e.symm (y + w)) - L.φ S.i₀.1 (S.e.symm y) - 2 * (h y w).re ≤ B * ‖w‖ ^ 2
  /-- The bound of the weight of `A`. -/
  MA : ℝ
  le_MA : ∀ z ∈ closedBall S.c S.r, |A.φ S.i₀.2 (S.e.symm z)| ≤ MA

/-- The weight of the spot in terms of the weights of `L` and `A`. -/
theorem Ψ_apply (k : ℕ) (z : Cn n) :
    S.Ψ k z = k * L.φ S.i₀.1 (S.e.symm z) + S.m₀ * A.φ S.i₀.2 (S.e.symm z) := rfl

/-- The data of the peak functions exist. -/
theorem nonempty_peaks [IsManifold 𝓘(ℝ, Cn n) ∞ X] : Nonempty S.Peaks := by
  classical
  have hr := S.r_pos
  obtain ⟨θ, hθ, hθ01, hθ1, hθs, M, -, hM, hMz⟩ :=
    exists_cutoff (0 : Cn n) (ρ := 2 / 9) (by norm_num)
  have hsub : closedBall S.c S.r ⊆ S.W :=
    (closedBall_subset_closedBall (by linarith)).trans S.ball_sub_W
  have hψ : ContDiffOn ℝ ∞ (L.φ S.i₀.1 ∘ S.e.symm) S.W :=
    (contDiffOn_weight L S.i₀.1 (S.𝒜.mem_atlas S.j)).mono
      fun z (hz : z ∈ S.W) ↦ ⟨hz.1, hz.2.1⟩
  obtain ⟨B, δ, hB, hδ, hδr, hm⟩ := exists_quadratic_model S.isOpen_W hψ hr S.b_pos hsub
    fun z hz v ↦ S.le_levi z (closedBall_subset_closedBall (by linarith) hz) v
  choose! h hh hm using hm
  have hψA : ContinuousOn (A.φ S.i₀.2 ∘ S.e.symm) (closedBall S.c S.r) :=
    ((contDiffOn_weight A S.i₀.2 (S.𝒜.mem_atlas S.j)).continuousOn.mono
      fun z (hz : z ∈ S.W) ↦ ⟨hz.1, hz.2.2⟩).mono hsub
  obtain ⟨MA, hMA⟩ := (isCompact_closedBall S.c S.r).exists_bound_of_continuousOn hψA
  exact ⟨⟨θ, hθ, hθ01, hθ1, (by norm_num at hθs; exact hθs), M, hM, hMz, B, hB, δ, hδ, hδr,
    h, hh, hm, MA, hMA⟩⟩

/-- The peak function at `y` in the chart of the spot. -/
def G (P : S.Peaks) (R : ℝ) (k : ℕ) (y : Cn n) : Cn n → ℂ :=
  peak P.θ (P.h y) (L.φ S.i₀.1 (S.e.symm y)) y R k

end Spot

end FM
