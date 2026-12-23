/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Big.Peaks
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# The lower bound of the dimension of the sections

A linear combination of the peak functions which is orthogonal to all the sections would be far
from all of them, against the two-step correction.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module TauCeti
open scoped ContDiff Topology ComplexConjugate ENNReal Manifold

namespace FM

variable {n : ℕ}

/-- The points of the lattice: Gaussian integers with coordinates in `[0, M)`. -/
def latticeVec {M : ℕ} (p : (Fin n → Fin M) × (Fin n → Fin M)) : Cn n :=
  WithLp.toLp 2 fun i ↦ ((p.1 i : ℕ) : ℂ) + ((p.2 i : ℕ) : ℂ) * Complex.I

/-- The norm of a lattice point is bounded by the size of the lattice. -/
theorem norm_latticeVec_le {M : ℕ} (p : (Fin n → Fin M) × (Fin n → Fin M)) :
    ‖latticeVec p‖ ≤ 2 * n * M := by
  have h : ∀ i, ‖latticeVec p i‖ ≤ 2 * M := fun i ↦ by
    change ‖((p.1 i : ℕ) : ℂ) + ((p.2 i : ℕ) : ℂ) * Complex.I‖ ≤ 2 * M
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast, Complex.norm_natCast, two_mul]
    exact add_le_add (by exact_mod_cast (p.1 i).isLt.le) (by exact_mod_cast (p.2 i).isLt.le)
  have h1 : ‖latticeVec p‖ ≤ ∑ i, ‖latticeVec p i‖ := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
  refine h1.trans ((Finset.sum_le_sum fun i _ ↦ h i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Distinct lattice points are at distance at least one. -/
theorem one_le_norm_latticeVec_sub {M : ℕ} {p q : (Fin n → Fin M) × (Fin n → Fin M)}
    (h : p ≠ q) : 1 ≤ ‖latticeVec p - latticeVec q‖ := by
  have : ∃ i, p.1 i ≠ q.1 i ∨ p.2 i ≠ q.2 i := by
    by_contra h0
    push Not at h0
    exact h (Prod.ext (funext fun i ↦ (h0 i).1) (funext fun i ↦ (h0 i).2))
  obtain ⟨i, hi⟩ := this
  refine le_trans ?_ (PiLp.norm_apply_le (latticeVec p - latticeVec q) i)
  have hint : ∀ a b : Fin M, a ≠ b → (1 : ℝ) ≤ |((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)| := by
    intro a b hab
    have h1 : ((a : ℕ) : ℤ) - (b : ℕ) ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast fun h ↦ hab (Fin.ext h)
    exact_mod_cast Int.one_le_abs h1
  have hz : (latticeVec p - latticeVec q) i =
      ((p.1 i : ℕ) : ℂ) + ((p.2 i : ℕ) : ℂ) * Complex.I -
        (((q.1 i : ℕ) : ℂ) + ((q.2 i : ℕ) : ℂ) * Complex.I) := rfl
  rw [hz]
  rcases hi with hi | hi
  · refine (hint _ _ hi).trans (le_of_eq_of_le ?_ (Complex.abs_re_le_norm _))
    simp
  · refine (hint _ _ hi).trans (le_of_eq_of_le ?_ (Complex.abs_im_le_norm _))
    simp

/-- A Gaussian factor beats a power. -/
theorem exists_pow_mul_exp_lt (m : ℕ) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ R : ℝ, 5 ≤ R ∧ (R ^ 2) ^ m * Real.exp (-(a * R ^ 2)) < ε := by
  have h1 : Tendsto (fun R : ℝ ↦ a * R ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).const_mul_atTop ha
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp h1).const_mul (a ^ m)⁻¹
  rw [mul_zero] at h2
  obtain ⟨R, hR, hR5⟩ := ((h2.eventually_lt_const hε).and (eventually_ge_atTop 5)).exists
  refine ⟨R, hR5, lt_of_eq_of_lt ?_ hR⟩
  have := (pow_pos ha m).ne'
  simp only [Function.comp_apply, mul_pow]
  field_simp

variable {X : Type*} [MetricSpace X] [ChartedSpace (Cn n) X]

/-- The product of the values of two compatible continuous families is continuous. -/
theorem continuous_val_mul_conj_val (E : HermitianLineBundle n X) {f g : E.ι → X → ℂ}
    (hfc : ∀ i, ContinuousOn (f i) (E.U i)) (hgc : ∀ i, ContinuousOn (g i) (E.U i))
    (hf : ∀ i j, ∀ x ∈ E.U i ∩ E.U j, f i x = E.g i j x * f j x)
    (hg : ∀ i j, ∀ x ∈ E.U i ∩ E.U j, g i x = E.g i j x * g j x) :
    Continuous fun x ↦ E.val f x * conj (E.val g x) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  obtain ⟨i, hi⟩ := E.exists_mem_U x
  have hn := (E.isOpen_U i).mem_nhds hi
  have h : ContinuousAt (fun y ↦ f i y * conj (g i y) * (Real.exp (-E.φ i y) : ℂ)) x :=
    (((hfc i).continuousAt hn).mul (Complex.continuous_conj.continuousAt.comp
      ((hgc i).continuousAt hn))).mul (Complex.continuous_ofReal.continuousAt.comp
        (((E.contMDiffOn_φ i).continuousOn.continuousAt hn).neg.rexp))
  refine h.congr ?_
  filter_upwards [hn] with y hy
  exact (E.val_mul_conj_val_of_trans hf hg hy).symm

variable [MeasurableSpace X] {V : Measure X}

/-- A combination of smooth compatible families which is orthogonal to the sections, if there are
more families than sections. -/
theorem exists_orthogonal [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V]
    [IsManifold 𝓘(ℂ, Cn n) ∞ X] (E : HermitianLineBundle n X) {Y : Type*} [Fintype Y]
    (g : Y → E.ι → X → ℂ) (hgc : ∀ p i, ContinuousOn (g p i) (E.U i))
    (hg : ∀ p i j, ∀ x ∈ E.U i ∩ E.U j, g p i x = E.g i j x * g p j x)
    (hcard : finrank ℂ E.sections < Fintype.card Y) :
    ∃ c : Y → ℂ, c ≠ 0 ∧ ∀ s ∈ E.sections,
      ∫ x, (∑ p, c p * E.val (g p) x) * conj (E.val s x) ∂V = 0 := by
  have := finiteDimensional_sections_of E
  set b := finBasis ℂ E.sections
  have hsc : ∀ s ∈ E.sections, ∀ i, ContinuousOn (s i) (E.U i) := fun s hs i ↦
    (hs.1 i).continuousOn
  have hint : ∀ p, ∀ s ∈ E.sections, Integrable (fun x ↦ E.val (g p) x * conj (E.val s x)) V :=
    fun p s hs ↦ (continuous_val_mul_conj_val E (hgc p) (hsc s hs) (hg p)
      hs.2.1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set T : (Y → ℂ) →ₗ[ℂ] (Fin (finrank ℂ E.sections) → ℂ) := LinearMap.pi fun β ↦
    ∑ p, (∫ x, E.val (g p) x * conj (E.val (b β).val x) ∂V) • LinearMap.proj p with hT
  have hTa : ∀ c β, T c β = ∫ x, (∑ p, c p * E.val (g p) x) * conj (E.val (b β).val x) ∂V := by
    intro c β
    simp only [hT, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ fun p _ ↦ (hint p _ (b β).property).const_mul _]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [integral_const_mul, mul_comm]
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := T) (by rwa [finrank_fin_fun, finrank_pi]))
  refine ⟨c, hc0, fun s hs ↦ ?_⟩
  have hsv : ∀ x, E.val s x = ∑ β, b.repr ⟨s, hs⟩ β * E.val (b β).val x := by
    intro x
    have h := congrArg (fun t : E.sections ↦ E.valₗ t.val x) (b.sum_repr ⟨s, hs⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at h
    exact h.symm
  have hi : ∀ β, Integrable (fun x ↦ (∑ p, c p * E.val (g p) x) * conj (E.val (b β).val x)) V := by
    intro β
    simp only [Finset.sum_mul, mul_assoc]
    exact integrable_finsetSum _ fun p _ ↦ (hint p _ (b β).property).const_mul _
  have hsum : ∀ x, (∑ p, c p * E.val (g p) x) * conj (E.val s x) =
      ∑ β, conj (b.repr ⟨s, hs⟩ β) *
        ((∑ p, c p * E.val (g p) x) * conj (E.val (b β).val x)) := by
    intro x
    rw [hsv x, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [map_mul]
    ring
  simp only [hsum]
  rw [integral_finsetSum _ fun β _ ↦ (hi β).const_mul _]
  refine Finset.sum_eq_zero fun β _ ↦ ?_
  rw [integral_const_mul, ← hTa, show T c = 0 from hc, Pi.zero_apply, mul_zero]

/-- A family orthogonal to the sections is not closer to any of them than to zero. -/
theorem integral_norm_sq_le_sub [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V]
    (E : HermitianLineBundle n X) {f s : E.ι → X → ℂ} (hfc : ∀ i, ContinuousOn (f i) (E.U i))
    (hf : ∀ i j, ∀ x ∈ E.U i ∩ E.U j, f i x = E.g i j x * f j x)
    (hsc : ∀ i, ContinuousOn (s i) (E.U i))
    (hs : ∀ i j, ∀ x ∈ E.U i ∩ E.U j, s i x = E.g i j x * s j x)
    (horth : ∫ x, E.val f x * conj (E.val s x) ∂V = 0) :
    ∫ x, ‖E.val f x‖ ^ 2 ∂V ≤ ∫ x, ‖E.val (f - s) x‖ ^ 2 ∂V := by
  have hi : ∀ h : X → ℝ, Continuous h → Integrable h V := fun h hh ↦
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)
  have h1 := hi _ (continuous_norm_sq_val E hfc hf)
  have h2 := hi _ (continuous_norm_sq_val E hsc hs)
  have h3 : Integrable (fun x ↦ E.val f x * conj (E.val s x)) V :=
    (continuous_val_mul_conj_val E hfc hsc hf hs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h4 : ∀ x, ‖E.val (f - s) x‖ ^ 2 = ‖E.val f x‖ ^ 2 + ‖E.val s x‖ ^ 2 -
      2 * (E.val f x * conj (E.val s x)).re := by
    intro x
    rw [val_sub, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
  have h3r : Integrable (fun x ↦ (E.val f x * conj (E.val s x)).re) V := h3.re
  have h5 : ∫ x, (E.val f x * conj (E.val s x)).re ∂V = 0 := by
    have := integral_re (𝕜 := ℂ) h3
    simp only [RCLike.re_to_complex] at this
    rw [this, horth, Complex.zero_re]
  have h12 : Integrable (fun x ↦ ‖E.val f x‖ ^ 2 + ‖E.val s x‖ ^ 2) V := h1.add h2
  simp only [h4]
  rw [integral_sub h12 (h3r.const_mul 2), integral_add h1 h2, integral_const_mul, h5, mul_zero,
    sub_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun x ↦ sq_nonneg _)

namespace Spot

variable {L A : HermitianLineBundle n X} (S : Spot L A V) (P : S.Peaks)

/-- The weight near a point `y` of the small ball, compared with the quadratic model. -/
private theorem peak_weight {y : Cn n} (hy : y ∈ closedBall S.c (S.r / 2)) {z : Cn n}
    (hz : z ∈ closedBall y (P.δ / 2)) :
    S.b / 2 * ‖z - y‖ ^ 2 ≤ L.φ S.i₀.1 (S.e.symm z) - L.φ S.i₀.1 (S.e.symm y) -
        2 * (P.h y (z - y)).re ∧
      L.φ S.i₀.1 (S.e.symm z) - L.φ S.i₀.1 (S.e.symm y) - 2 * (P.h y (z - y)).re ≤
        P.B * ‖z - y‖ ^ 2 ∧ |A.φ S.i₀.2 (S.e.symm z)| ≤ P.MA := by
  have hzy : ‖z - y‖ ≤ P.δ := by
    have := mem_closedBall_iff_norm.1 hz
    linarith [P.δ_pos]
  have h := P.model y hy (z - y) hzy
  rw [add_sub_cancel] at h
  refine ⟨h.1, h.2, P.le_MA z ?_⟩
  rw [mem_closedBall] at hz hy ⊢
  linarith [dist_triangle z y S.c, P.δ_le, S.r_pos]

private theorem exp_peak_weight (k : ℕ) (y z : Cn n) :
    Real.exp (2 * k * (P.h y (z - y)).re + k * L.φ S.i₀.1 (S.e.symm y)) *
      Real.exp (-S.Ψ k z) = Real.exp (-(k * (L.φ S.i₀.1 (S.e.symm z) -
        L.φ S.i₀.1 (S.e.symm y) - 2 * (P.h y (z - y)).re)) -
          S.m₀ * A.φ S.i₀.2 (S.e.symm z)) := by
  rw [← Real.exp_add, S.Ψ_apply]
  ring_nf

private theorem integrableOn_mul_exp_Ψ [IsManifold 𝓘(ℝ, Cn n) ∞ X]
    (k : ℕ) {u : Cn n → ℝ} (hu : Continuous u) :
    IntegrableOn (fun z ↦ u z * Real.exp (-S.Ψ k z)) (ball S.c (3 * S.r)) := by
  have hr := S.r_pos
  have hΨc : ContinuousOn (S.Ψ k) (closedBall S.c (3 * S.r)) :=
    (S.contDiffOn_Ψ k).continuousOn.mono
      ((closedBall_subset_closedBall (by linarith)).trans S.ball_sub_W)
  exact (ContinuousOn.integrableOn_compact (isCompact_closedBall S.c (3 * S.r))
    (hu.continuousOn.mul hΨc.neg.rexp)).mono_set ball_subset_closedBall

/-- The peak function is not small. -/
private theorem le_integral_peak [IsManifold 𝓘(ℝ, Cn n) ∞ X]
    {R : ℝ} {k : ℕ} (hk : 1 ≤ k) (hR5 : 5 ≤ R)
    (hRδ : R ≤ P.δ * Real.sqrt k) {y : Cn n} (hy : y ∈ closedBall S.c (S.r / 2)) :
    Real.exp (-(S.m₀ * P.MA) - P.B) * volume.real (ball (0 : Cn n) 1) / k ^ n ≤
      ∫ z in ball S.c (3 * S.r), ‖S.G P R k y z‖ ^ 2 * Real.exp (-S.Ψ k z) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have hq2 : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk0.le
  have hR : 0 < R := by linarith
  have hr := S.r_pos
  obtain ⟨hGc, -, hGn, -⟩ := peak_estimates (p := L.φ S.i₀.1 (S.e.symm y))
    (y := y) P.θ_smooth P.θ_one P.θ_supp P.le_M₀ P.dθ_zero (P.h_diff y hy) hR hk
  change ContDiff ℝ ∞ (S.G P R k y) at hGc
  set s₁ : ℝ := (Real.sqrt k)⁻¹ with hs₁
  have hs₁0 : 0 < s₁ := inv_pos.2 hq
  have hs₁δ : s₁ ≤ P.δ / 2 := by
    rw [hs₁, inv_eq_one_div, div_le_iff₀ hq]
    nlinarith
  have hks : (k : ℝ) * s₁ ^ 2 = 1 := by
    rw [hs₁, inv_pow, hq2, mul_inv_cancel₀ hk0.ne']
  have hb1 : ball y s₁ ⊆ ball S.c (3 * S.r) := fun z hz ↦ by
    rw [mem_ball] at hz ⊢
    rw [mem_closedBall] at hy
    linarith [dist_triangle z y S.c, P.δ_le]
  have hpt : ∀ z ∈ ball y s₁, Real.exp (-(S.m₀ * P.MA) - P.B) ≤
      ‖S.G P R k y z‖ ^ 2 * Real.exp (-S.Ψ k z) := by
    intro z hz
    have hzs : z ∈ closedBall y (P.δ / 2) :=
      closedBall_subset_closedBall hs₁δ (ball_subset_closedBall hz)
    have hz1 : ‖z - y‖ ≤ s₁ := (mem_ball_iff_norm.1 hz).le
    have hz2 : ‖z - y‖ ≤ 2 * R / (9 * Real.sqrt k) := by
      refine hz1.trans ?_
      rw [hs₁, inv_eq_one_div, div_le_div_iff₀ hq (by positivity)]
      nlinarith
    change _ ≤ ‖peak _ _ _ _ _ _ z‖ ^ 2 * _
    rw [hGn z hz2, S.exp_peak_weight P]
    refine Real.exp_le_exp.2 ?_
    obtain ⟨-, h2, h3⟩ := S.peak_weight P hy hzs
    have h4 : (k : ℝ) * (P.B * ‖z - y‖ ^ 2) ≤ P.B := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hz1 2) P.B_nonneg) hk0.le).trans_eq ?_
      linear_combination P.B * hks
    have h5 := mul_le_mul_of_nonneg_left h2 hk0.le
    have h6 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h3)
      (Nat.cast_nonneg (α := ℝ) S.m₀)
    linarith
  have hf := S.integrableOn_mul_exp_Ψ k (hGc.continuous.norm.pow 2)
  refine le_trans ?_ (setIntegral_mono_set hf (Eventually.of_forall fun z ↦ by positivity)
    (Eventually.of_forall hb1))
  refine le_trans (le_of_eq ?_) (setIntegral_ge_of_const_le_real measurableSet_ball
    measure_ball_lt_top.ne hpt (hf.mono_set hb1))
  rw [volumeReal_ball_Cn y hs₁0, pow_mul, hs₁, inv_pow, hq2, inv_pow]
  ring

/-- The `∂̄` of the peak function is exponentially small. -/
private theorem integral_dbar_peak_le [IsManifold 𝓘(ℝ, Cn n) ∞ X]
    {R : ℝ} {k : ℕ} (hk : 1 ≤ k) (hR5 : 5 ≤ R)
    (hRδ : R ≤ P.δ * Real.sqrt k) {y : Cn n} (hy : y ∈ closedBall S.c (S.r / 2)) :
    ∫ z in ball S.c (3 * S.r), ‖conjWirtingerDeriv (S.G P R k y) z‖ ^ 2 *
        Real.exp (-S.Ψ k z) ≤
      P.M₀ ^ 2 * Real.exp (S.m₀ * P.MA) * volume.real (ball (0 : Cn n) 1) *
        ((R ^ 2) ^ n * Real.exp (-(2 * S.b / 81 * R ^ 2))) * k / k ^ n := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have hq2 : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk0.le
  have hR : 0 < R := by linarith
  obtain ⟨-, -, -, hGd, hG0, hG1⟩ := peak_estimates (p := L.φ S.i₀.1 (S.e.symm y))
    (y := y) P.θ_smooth P.θ_one P.θ_supp P.le_M₀ P.dθ_zero (P.h_diff y hy) hR hk
  set s : ℝ := R / (2 * Real.sqrt k) with hs
  have hs0 : 0 < s := by positivity
  have hsδ : s ≤ P.δ / 2 := by
    have h1 : R / Real.sqrt k ≤ P.δ := by rwa [div_le_iff₀ hq]
    have : s = R / Real.sqrt k / 2 := by
      rw [hs]
      ring
    linarith
  set K : ℝ := (P.M₀ * (Real.sqrt k / R)) ^ 2 *
    (Real.exp (-(2 * S.b / 81 * R ^ 2)) * Real.exp (S.m₀ * P.MA)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hbs : ball y s ⊆ ball S.c (3 * S.r) := fun z hz ↦ by
    rw [mem_ball] at hz ⊢
    rw [mem_closedBall] at hy
    linarith [dist_triangle z y S.c, P.δ_le, S.r_pos]
  have h3s : R / (3 * Real.sqrt k) < s := by
    rw [hs]
    exact div_lt_div_of_pos_left hR (by positivity) (by linarith)
  have hzero : ∀ z ∈ ball S.c (3 * S.r) \ ball y s,
      ‖conjWirtingerDeriv (S.G P R k y) z‖ ^ 2 * Real.exp (-S.Ψ k z) = 0 := by
    intro z hz
    have h1 : s ≤ ‖z - y‖ := by
      have := hz.2
      rwa [mem_ball_iff_norm, not_lt] at this
    have h2 : conjWirtingerDeriv (S.G P R k y) z = 0 := hG1 z (h3s.trans_le h1)
    rw [h2, norm_zero, zero_pow two_ne_zero, zero_mul]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hbs hzero]
  have hpt : ∀ z ∈ ball y s, ‖‖conjWirtingerDeriv (S.G P R k y) z‖ ^ 2 *
      Real.exp (-S.Ψ k z)‖ ≤ K := by
    intro z hz
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases h1 : ‖z - y‖ ≤ 2 * R / (9 * Real.sqrt k)
    · have h2 : conjWirtingerDeriv (S.G P R k y) z = 0 := hG0 z h1
      rw [h2, norm_zero, zero_pow two_ne_zero, zero_mul]
      exact hK0
    have hzs : z ∈ closedBall y (P.δ / 2) :=
      closedBall_subset_closedBall hsδ (ball_subset_closedBall hz)
    refine (mul_le_mul_of_nonneg_right (hGd z) (Real.exp_nonneg _)).trans ?_
    rw [hK, mul_assoc, S.exp_peak_weight P, ← Real.exp_add (-(2 * S.b / 81 * R ^ 2))]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
    obtain ⟨h2, -, h3⟩ := S.peak_weight P hy hzs
    have h4 : 2 * S.b / 81 * R ^ 2 ≤ k * (S.b / 2 * ‖z - y‖ ^ 2) := by
      have h5 := pow_le_pow_left₀ (by positivity) (not_le.1 h1).le 2
      have h6 : (k : ℝ) * (S.b / 2 * (2 * R / (9 * Real.sqrt k)) ^ 2) =
          2 * S.b / 81 * R ^ 2 := by
        rw [div_pow, mul_pow 9, hq2]
        field_simp
        ring
      rw [← h6]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5
        (by linarith [S.b_pos])) hk0.le
    have h7 := mul_le_mul_of_nonneg_left h2 hk0.le
    have h8 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans h3)
      (Nat.cast_nonneg (α := ℝ) S.m₀)
    linarith
  refine (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const measure_ball_lt_top
    hpt).trans ?_)
  rw [volumeReal_ball_Cn y hs0]
  set V1 := volume.real (ball (0 : Cn n) 1)
  have hV10 : 0 ≤ V1 := measureReal_nonneg
  have hs2 : s ^ (2 * n) ≤ (R ^ 2) ^ n / k ^ n := by
    rw [pow_mul, ← div_pow]
    refine pow_le_pow_left₀ (sq_nonneg _) ?_ n
    rw [hs, div_pow, mul_pow, hq2]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hk0 (by linarith)
  have hKle : K ≤ P.M₀ ^ 2 * k *
      (Real.exp (-(2 * S.b / 81 * R ^ 2)) * Real.exp (S.m₀ * P.MA)) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [mul_pow, div_pow, hq2]
    exact mul_le_mul_of_nonneg_left (div_le_self hk0.le (one_le_pow₀ (by linarith)))
      (sq_nonneg _)
  refine (mul_le_mul hKle (mul_le_mul_of_nonneg_left hs2 hV10)
    (mul_nonneg hV10 (by positivity)) (by positivity)).trans_eq ?_
  ring

/-- The estimates of the peak function at `y` in the weighted norms of the chart. -/
theorem peak_integrals [IsManifold 𝓘(ℝ, Cn n) ∞ X] {R : ℝ} {k : ℕ} (hk : 1 ≤ k) (hR5 : 5 ≤ R)
    (hRδ : R ≤ P.δ * Real.sqrt k) {y : Cn n} (hy : y ∈ closedBall S.c (S.r / 2)) :
    ContDiff ℝ ∞ (S.G P R k y) ∧
      tsupport (S.G P R k y) ⊆ closedBall y (R / (3 * Real.sqrt k)) ∧
      Real.exp (-(S.m₀ * P.MA) - P.B) * volume.real (ball (0 : Cn n) 1) / k ^ n ≤
        ∫ z in ball S.c (3 * S.r), ‖S.G P R k y z‖ ^ 2 * Real.exp (-S.Ψ k z) ∧
      ∫ z in ball S.c (3 * S.r), ‖conjWirtingerDeriv (S.G P R k y) z‖ ^ 2 *
          Real.exp (-S.Ψ k z) ≤
        P.M₀ ^ 2 * Real.exp (S.m₀ * P.MA) * volume.real (ball (0 : Cn n) 1) *
          ((R ^ 2) ^ n * Real.exp (-(2 * S.b / 81 * R ^ 2))) * k / k ^ n := by
  obtain ⟨hGc, hGs, -⟩ := peak_estimates (p := L.φ S.i₀.1 (S.e.symm y))
    (y := y) P.θ_smooth P.θ_one P.θ_supp P.le_M₀ P.dθ_zero (P.h_diff y hy)
    (R := R) (by linarith) hk
  exact ⟨hGc, hGs, S.le_integral_peak P hk hR5 hRδ hy,
    S.integral_dbar_peak_le P hk hR5 hRδ hy⟩

omit [MeasurableSpace X] in
/-- The extension by zero commutes with finite sums. -/
theorem extSection_sum {Y : Type*} [Fintype Y] (E : HermitianLineBundle n X) (i₀ : E.ι)
    (e : OpenPartialHomeomorph X (Cn n)) (c : Y → ℂ) (u : Y → Cn n → ℂ) (i : E.ι) (x : X) :
    extSection E i₀ e (fun z ↦ ∑ p, c p * u p z) i x = ∑ p, c p * extSection E i₀ e (u p) i x := by
  classical
  simp only [extSection]
  split_ifs
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  · simp

omit [MeasurableSpace X] in
/-- The values of a finite linear combination of families. -/
theorem val_sum {Y : Type*} [Fintype Y] (E : HermitianLineBundle n X) (c : Y → ℂ)
    (f : Y → E.ι → X → ℂ) (g : E.ι → X → ℂ) (h : ∀ i x, g i x = ∑ p, c p * f p i x) (x : X) :
    E.val g x = ∑ p, c p * E.val (f p) x := by
  simp only [HermitianLineBundle.val, h, Finset.sum_mul, mul_assoc]

/-- A lattice of points in the small ball, with spacing `R / √k`. -/
private theorem exists_lattice (hn : 1 ≤ n) {R : ℝ} {k : ℕ} (hR0 : 0 < R) (hk : 1 ≤ k)
    (hkr : 4 * n * R ≤ S.r * Real.sqrt k) :
    ∃ M : ℕ, ∃ y : (Fin n → Fin M) × (Fin n → Fin M) → Cn n,
      (∀ p, y p ∈ closedBall S.c (S.r / 2)) ∧
      (S.r / (8 * n * R)) ^ (2 * n) * (k : ℝ) ^ n ≤
        Fintype.card ((Fin n → Fin M) × (Fin n → Fin M)) ∧
      ∀ z p p', z ∈ closedBall (y p) (R / (3 * Real.sqrt k)) →
        z ∈ closedBall (y p') (R / (3 * Real.sqrt k)) → p = p' := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have hq2 : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk0.le
  have hr := S.r_pos
  set t : ℝ := S.r * Real.sqrt k / (4 * n * R) with ht
  have ht1 : 1 ≤ t := by
    rw [ht, le_div_iff₀ (by positivity)]
    linarith
  set M : ℕ := ⌊t⌋₊ with hM
  have hMt : (M : ℝ) ≤ t := Nat.floor_le (zero_le_one.trans ht1)
  have hMt2 : t / 2 ≤ M := by
    have h1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.le_floor (α := ℝ) (n := 1) (by simpa using ht1)
    have h2 := Nat.lt_floor_add_one t
    rw [← hM] at h2
    linarith
  have hRq : 0 < R / Real.sqrt k := div_pos hR0 hq
  refine ⟨M, fun p ↦ S.c + (R / Real.sqrt k) • latticeVec p, fun p ↦ ?_, ?_, ?_⟩
  · rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hRq.le]
    refine (mul_le_mul_of_nonneg_left ((norm_latticeVec_le p).trans
      (mul_le_mul_of_nonneg_left hMt (by positivity))) hRq.le).trans_eq ?_
    rw [ht]
    field_simp
    ring
  · have hc : (Fintype.card ((Fin n → Fin M) × (Fin n → Fin M)) : ℝ) = (M : ℝ) ^ (2 * n) := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, two_mul,
        pow_add]
      push_cast
      ring
    rw [hc]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) hMt2 (2 * n))
    rw [show (k : ℝ) ^ n = Real.sqrt k ^ (2 * n) by rw [pow_mul, hq2], ← mul_pow, ht]
    congr 1
    field_simp
    ring
  · intro z p p' h1 h2
    by_contra hne
    have h3 : R / Real.sqrt k ≤
        dist (S.c + (R / Real.sqrt k) • latticeVec p)
          (S.c + (R / Real.sqrt k) • latticeVec p') := by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
        Real.norm_of_nonneg hRq.le]
      exact le_mul_of_one_le_right hRq.le (one_le_norm_latticeVec_sub hne)
    have h4 := dist_triangle_left (S.c + (R / Real.sqrt k) • latticeVec p)
      (S.c + (R / Real.sqrt k) • latticeVec p') z
    have h5 : R / (3 * Real.sqrt k) = R / Real.sqrt k / 3 := by
      field_simp
    rw [mem_closedBall] at h1 h2
    linarith

/-- The squared norms of a combination of functions with disjoint supports, and of its `∂̄`. -/
private theorem norm_sq_combination {Y : Type*} [Fintype Y] (c : Y → ℂ) {u : Y → Cn n → ℂ}
    (hu : ∀ p, ContDiff ℝ ∞ (u p)) {K : Y → Set (Cn n)} (hK : ∀ p, tsupport (u p) ⊆ K p)
    (hdisj : ∀ z p p', z ∈ K p → z ∈ K p' → p = p') (z : Cn n) :
    ‖∑ p, c p * u p z‖ ^ 2 = ∑ p, ‖c p‖ ^ 2 * ‖u p z‖ ^ 2 ∧
      ‖conjWirtingerDeriv (fun z ↦ ∑ p, c p * u p z) z‖ ^ 2 =
        ∑ p, ‖c p‖ ^ 2 * ‖conjWirtingerDeriv (u p) z‖ ^ 2 := by
  have hd : ∀ p, DifferentiableAt ℝ (u p) z := fun p ↦
    (hu p).contDiffAt.differentiableAt (by simp)
  constructor
  · refine (norm_sq_sum_of_subsingleton _ fun p p' hp hp' ↦ ?_).trans ?_
    · exact hdisj z p p' (hK p (subset_tsupport _ (right_ne_zero_of_mul hp)))
        (hK p' (subset_tsupport _ (right_ne_zero_of_mul hp')))
    · exact Finset.sum_congr rfl fun p _ ↦ by rw [norm_mul, mul_pow]
  · have hsum : conjWirtingerDeriv (fun z ↦ ∑ p, c p * u p z) z =
        ∑ p, c p • conjWirtingerDeriv (u p) z := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have h1 : fderiv ℝ (fun z ↦ ∑ p, c p * u p z) z = ∑ p, c p • fderiv ℝ (u p) z := by
        refine (fderiv_fun_sum fun p _ ↦ (hd p).const_mul _).trans ?_
        exact Finset.sum_congr rfl fun p _ ↦ fderiv_const_mul (hd p) _
      simp only [conjWirtingerDeriv_apply, h1, sum_apply,
        smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have hmem : ∀ p, c p • conjWirtingerDeriv (u p) z ≠ 0 → z ∈ K p := fun p hp ↦ by
      refine hK p (by_contra fun h ↦ hp ?_)
      rw [conjWirtingerDeriv_of_notMem_tsupport h, smul_zero]
    rw [hsum]
    refine (norm_sq_sum_of_subsingleton _ fun p p' hp hp' ↦ ?_).trans ?_
    · exact hdisj z p p' (hmem p hp) (hmem p' hp')
    · exact Finset.sum_congr rfl fun p _ ↦ by rw [norm_smul, mul_pow]

/-- The weighted norm of a sum of squares. -/
private theorem setIntegral_sum_sq [IsManifold 𝓘(ℝ, Cn n) ∞ X]
    (k : ℕ) {Y : Type*} [Fintype Y] (c : Y → ℂ)
    {F : Cn n → ℝ} {f : Y → Cn n → ℝ} (hf : ∀ p, Continuous (f p))
    (hF : ∀ z, F z = ∑ p, ‖c p‖ ^ 2 * f p z) :
    ∫ z in ball S.c (3 * S.r), F z * Real.exp (-S.Ψ k z) =
      ∑ p, ‖c p‖ ^ 2 * ∫ z in ball S.c (3 * S.r), f p z * Real.exp (-S.Ψ k z) := by
  simp only [hF, Finset.sum_mul, mul_assoc, ← integral_const_mul]
  exact integral_finsetSum _ fun p _ ↦ (S.integrableOn_mul_exp_Ψ k (hf p)).const_mul _

/-- The weighted norm in the chart is bounded by the norm of the extension in `X`. -/
private theorem setIntegral_le_norm_extSection [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X]
    [IsManifold 𝓘(ℝ, Cn n) ∞ X] [BorelSpace X] [IsFiniteMeasure V] (k : ℕ) {G : Cn n → ℂ}
    (hG : ContDiff ℝ ∞ G) (hGs : tsupport G ⊆ closedBall S.c S.r) :
    ∫ z in ball S.c (3 * S.r), ‖G z‖ ^ 2 * Real.exp (-S.Ψ k z) ≤
      S.𝒜.A * ∫ x, ‖(S.E k).val (extSection (S.E k) S.i₀ S.e G) x‖ ^ 2 ∂V := by
  classical
  have hr := S.r_pos
  have hfit := S.fitting k (t := S.r) (by linarith)
  have hsmG := isSmoothSection_extSection hfit (S.𝒜.mem_atlas S.j) hG hGs
  have h3 : ball S.c (3 * S.r) ⊆ closedBall (S.𝒜.c S.j) (4 * S.𝒜.ρ) :=
    ((ball_subset_ball (by linarith)).trans ball_subset_closedBall).trans S.ball_sub
  have htar : ball S.c (3 * S.r) ⊆ S.e.target := h3.trans (S.𝒜.closedBall_subset S.j)
  have h := setIntegral_comp_chart_le (V := V) S.𝒜 S.j h3
    (continuous_norm_sq_val (S.E k) (fun i ↦ (hsmG.1 i).continuousOn) hsmG.2)
    (fun _ ↦ sq_nonneg _)
  refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_)) h
  change _ = ‖(S.E k).val (extSection (S.E k) S.i₀ S.e G) (S.e.symm z)‖ ^ 2
  rw [norm_sq_val_extSection hfit hGs, ite_eq_left (S.e.map_target (htar hz)),
    S.e.right_inv (htar hz)]
  rfl

/-- The final inequality of the constants is impossible. -/
private theorem false_of_chain {a1 a2 A C F N k K : ℝ} (ha1 : 0 < a1) (ha2 : 0 ≤ a2)
    (hA : 0 < A) (hC : 0 ≤ C) (hF : 0 ≤ F) (hN : 0 < N) (hk : 0 < k) (hK : 0 < K)
    (hsmall : F < a1 / (2 * A) / (C * a2 + 1))
    (h : N * (a1 / K) ≤ A * (C / k * (N * (a2 * F * k / K) + a1 * k * N / (4 * A * (C + 1) * K)))) :
    False := by
  have h1 : C * a2 * F < a1 / (2 * A) := by
    have h2 := (lt_div_iff₀ (add_pos_of_nonneg_of_pos (mul_nonneg hC ha2) one_pos)).1 hsmall
    refine lt_of_le_of_lt ?_ h2
    rw [mul_comm F]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hF
  have h3 : A * (C / k * (N * (a2 * F * k / K) + a1 * k * N / (4 * A * (C + 1) * K))) =
      N / K * (A * (C * a2 * F) + C / (C + 1) * (a1 / 4)) := by
    have : C + 1 ≠ 0 := by positivity
    field_simp
  have h4 : A * (C * a2 * F) < a1 / 2 := by
    refine (mul_lt_mul_of_pos_left h1 hA).trans_eq ?_
    field_simp
  have h5 : C / (C + 1) * (a1 / 4) ≤ a1 / 4 :=
    mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have h6 : N / K * (A * (C * a2 * F) + C / (C + 1) * (a1 / 4)) < N / K * a1 :=
    mul_lt_mul_of_pos_left (by linarith) (div_pos hN hK)
  rw [h3] at h
  refine absurd (h.trans_lt h6) (not_lt.2 (le_of_eq ?_))
  ring

/-- **The lower bound of the dimension.** -/
theorem exists_le_finrank [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X]
    [IsManifold 𝓘(ℝ, Cn n) ∞ X] [BorelSpace X] [IsFiniteMeasure V] (hn : 1 ≤ n) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ k : ℕ in atTop, c₁ * k ^ n ≤ finrank ℂ (S.E k).sections := by
  classical
  obtain ⟨P⟩ := S.nonempty_peaks
  obtain ⟨C, hC0, hstep⟩ := S.exists_two_step
  have hr := S.r_pos
  have hA : 0 < S.𝒜.A := zero_lt_one.trans_le S.𝒜.one_le_A
  set V1 := volume.real (ball (0 : Cn n) 1)
  have hV10 : 0 < V1 := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne
  set a1 : ℝ := Real.exp (-(S.m₀ * P.MA) - P.B) * V1
  set a2 : ℝ := P.M₀ ^ 2 * Real.exp (S.m₀ * P.MA) * V1
  have ha10 : 0 < a1 := mul_pos (Real.exp_pos _) hV10
  have ha20 : 0 ≤ a2 := by positivity
  obtain ⟨R, hR5, hR⟩ := exists_pow_mul_exp_lt n (a := 2 * S.b / 81)
    (ε := a1 / (2 * S.𝒜.A) / (C * a2 + 1)) (by linarith [S.b_pos])
    (div_pos (by positivity) (add_pos_of_nonneg_of_pos (mul_nonneg hC0 ha20) one_pos))
  have hR0 : 0 < R := by linarith
  refine ⟨(S.r / (8 * n * R)) ^ (2 * n), by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity, ?_⟩
  have hsq : Tendsto (fun k : ℕ ↦ Real.sqrt k) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, (hsq.const_mul_atTop P.δ_pos).eventually_ge_atTop R,
    (hsq.const_mul_atTop hr).eventually_ge_atTop (4 * n * R)] with k hk hkδ hkr
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  obtain ⟨M, y, hyc, hcount, hdisj⟩ := S.exists_lattice hn hR0 hk hkr
  refine hcount.trans ?_
  norm_cast
  by_contra hlt
  push Not at hlt
  -- the peak functions
  have hest := fun p ↦ S.peak_integrals P hk hR5 hkδ (hyc p)
  have hGs : ∀ p, tsupport (S.G P R k (y p)) ⊆ closedBall S.c S.r := fun p z hz ↦ by
    have h1 := (hest p).2.1 hz
    have h2 : R / (3 * Real.sqrt k) ≤ S.r / 2 := by
      have h3 : R / Real.sqrt k ≤ S.r / 2 := by
        have := P.δ_le
        have h4 : R / Real.sqrt k ≤ P.δ := by rwa [div_le_iff₀ hq]
        linarith
      refine le_trans ?_ h3
      exact div_le_div_of_nonneg_left hR0.le hq (by linarith)
    have h5 := mem_closedBall.1 (hyc p)
    rw [mem_closedBall] at h1 ⊢
    linarith [dist_triangle z (y p) S.c]
  have hfit := S.fitting k (t := S.r) (by linarith)
  set g : (Fin n → Fin M) × (Fin n → Fin M) → (S.E k).ι → X → ℂ := fun p ↦
    extSection (S.E k) S.i₀ S.e (S.G P R k (y p))
  have hsm : ∀ p, (S.E k).IsSmoothSection (g p) := fun p ↦
    isSmoothSection_extSection hfit (S.𝒜.mem_atlas S.j) (hest p).1 (hGs p)
  obtain ⟨c, hc0, horth⟩ := exists_orthogonal (V := V) (S.E k) g
    (fun p i ↦ ((hsm p).1 i).continuousOn) (fun p ↦ (hsm p).2) hlt
  set G : Cn n → ℂ := fun z ↦ ∑ p, c p * S.G P R k (y p) z
  have hGsm : ContDiff ℝ ∞ G := ContDiff.sum fun p _ ↦ contDiff_const.mul (hest p).1
  have hGsupp : tsupport G ⊆ closedBall S.c S.r := by
    refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    exact hGs p (subset_tsupport _ (right_ne_zero_of_mul hp))
  have hcomb := norm_sq_combination c (fun p ↦ (hest p).1) (fun p ↦ (hest p).2.1) hdisj
  set N : ℝ := ∑ p, ‖c p‖ ^ 2 with hN
  have hN0 : 0 < N := by
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hc0
    refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨p, Finset.mem_univ _, ?_⟩
    exact pow_pos (norm_pos_iff.2 hp) 2
  have hlow : N * (a1 / k ^ n) ≤ ∫ z in ball S.c (3 * S.r), ‖G z‖ ^ 2 * Real.exp (-S.Ψ k z) := by
    rw [S.setIntegral_sum_sq k c (f := fun p z ↦ ‖S.G P R k (y p) z‖ ^ 2)
      (fun p ↦ (hest p).1.continuous.norm.pow 2) (fun z ↦ (hcomb z).1), hN, Finset.sum_mul]
    exact Finset.sum_le_sum fun p _ ↦
      mul_le_mul_of_nonneg_left (hest p).2.2.1 (sq_nonneg _)
  set F : ℝ := (R ^ 2) ^ n * Real.exp (-(2 * S.b / 81 * R ^ 2))
  have hup : ∫ z in ball S.c (3 * S.r), ‖conjWirtingerDeriv G z‖ ^ 2 * Real.exp (-S.Ψ k z) ≤
      N * (a2 * F * k / k ^ n) := by
    have hdc : ∀ p, Continuous fun z ↦ ‖conjWirtingerDeriv (S.G P R k (y p)) z‖ ^ 2 := by
      intro p
      have h2 : ContDiff ℝ 2 (S.G P R k (y p)) :=
        (hest p).1.of_le (by exact WithTop.coe_le_coe.2 le_top)
      exact (h2.of_le one_le_two).continuous_conjWirtingerDeriv.norm.pow 2
    rw [S.setIntegral_sum_sq k c hdc (fun z ↦ (hcomb z).2), hN, Finset.sum_mul]
    exact Finset.sum_le_sum fun p _ ↦
      mul_le_mul_of_nonneg_left (hest p).2.2.2 (sq_nonneg _)
  -- the two-step correction
  set ε : ℝ := a1 * k * N / (4 * S.𝒜.A * (C + 1) * k ^ n)
  have hε0 : 0 < ε := by positivity
  obtain ⟨s, hs, hsb⟩ := hstep k hk G hGsm hGsupp ε hε0
  have hsmG := isSmoothSection_extSection hfit (S.𝒜.mem_atlas S.j) hGsm hGsupp
  set f := extSection (S.E k) S.i₀ S.e G
  have hfv : ∀ x, (S.E k).val f x = ∑ p, c p * (S.E k).val (g p) x :=
    val_sum (S.E k) c g f fun i x ↦ extSection_sum (S.E k) S.i₀ S.e c _ i x
  have hfar := integral_norm_sq_le_sub (V := V) (S.E k) (fun i ↦ (hsmG.1 i).continuousOn)
    hsmG.2 (fun i ↦ (hs.1 i).continuousOn) hs.2.1 (by
      simp only [hfv]
      exact horth s hs)
  have hchain : N * (a1 / k ^ n) ≤ S.𝒜.A * (C / k * (N * (a2 * F * k / k ^ n) + ε)) :=
    hlow.trans ((S.setIntegral_le_norm_extSection k hGsm hGsupp).trans
      (mul_le_mul_of_nonneg_left (hfar.trans (hsb.trans
        (mul_le_mul_of_nonneg_left (add_le_add hup le_rfl) (div_nonneg hC0 hk0.le)))) hA.le))
  exact false_of_chain ha10 ha20 hA hC0 (by positivity) hN0 hk0 (pow_pos hk0 n) hR hchain

end Spot

end FM
