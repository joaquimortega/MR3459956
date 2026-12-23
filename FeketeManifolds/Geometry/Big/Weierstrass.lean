/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Contour.Argument.PowerSum
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# The local Weierstrass step

Let `σ` be holomorphic near `closedBall 0 R × closedBall 0 δ ⊆ E × ℂ` and without zeros on
`closedBall 0 R × sphere 0 δ`. The zeros of `σ(z, ·)` in the disc are the zeros of a monic
polynomial `W(z, ·)` whose coefficients are holomorphic in `z` (their power sums are contour
integrals), `σ = u W` with `u` without zeros, and every holomorphic `s` can be divided:
`s = q σ + ∑_{i<d} a_i(z) w^i`. The coefficients `a_i` of the remainder are given by contour
integrals: they are linear in `s`, vanish on the multiples of `σ`, and are bounded by the values of
`s` on the distinguished circle.
-/

@[expose] public noncomputable section

open Metric Set Filter Complex
open scoped Topology Real

namespace FM.Weierstrass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- `s` is holomorphic near the closed polydisc. -/
def Hol (R δ : ℝ) (s : E × ℂ → ℂ) : Prop :=
  ∀ z ∈ closedBall (0 : E) R, ∀ ζ ∈ closedBall (0 : ℂ) δ, AnalyticAt ℂ s (z, ζ)

/-- A Weierstrass polydisc for `σ`. -/
structure IsPolydisc (σ : E × ℂ → ℂ) (R δ : ℝ) : Prop where
  R_pos : 0 < R
  δ_pos : 0 < δ
  hol : Hol R δ σ
  ne_zero : ∀ z ∈ closedBall (0 : E) R, ∀ ζ ∈ sphere (0 : ℂ) δ, σ (z, ζ) ≠ 0

/-- The zeros of `σ(z, ·)` in the disc. -/
def zeros (σ : E × ℂ → ℂ) (δ : ℝ) (z : E) : Multiset ℂ :=
  AnalyticOnNhd.zeroMultiset (fun w ↦ σ (z, w)) (ball 0 δ)

/-- The Weierstrass polynomial. -/
def poly (σ : E × ℂ → ℂ) (δ : ℝ) (z : E) (w : ℂ) : ℂ :=
  ((zeros σ δ z).map fun a ↦ w - a).prod

/-- The degree of the Weierstrass polynomial. -/
def degree (σ : E × ℂ → ℂ) (δ : ℝ) : ℕ := (zeros σ δ 0).card

/-- The coefficients of the Weierstrass polynomial. -/
def coeff (σ : E × ℂ → ℂ) (δ : ℝ) (j : ℕ) (z : E) : ℂ :=
  (-1) ^ (degree σ δ - j) * (zeros σ δ z).esymm (degree σ δ - j)

/-- The coefficients of the remainder of the division of `s` by `σ`. -/
def remCoeff (σ : E × ℂ → ℂ) (δ : ℝ) (s : E × ℂ → ℂ) (i : ℕ) (z : E) : ℂ :=
  ∑ j ∈ Finset.range (degree σ δ + 1), if i < j then coeff σ δ j z *
    ((2 * π * I)⁻¹ * ∮ ζ in C(0, δ), s (z, ζ) * ζ ^ (j - 1 - i) / poly σ δ z ζ) else 0

variable {σ : E × ℂ → ℂ} {R δ : ℝ}

/-- The conditions on the parameter that persist in a neighbourhood. -/
private def Good (σ : E × ℂ → ℂ) (δ : ℝ) (z : E) : Prop :=
  (∀ ζ ∈ closedBall (0 : ℂ) δ, AnalyticAt ℂ σ (z, ζ)) ∧ ∀ ζ ∈ sphere (0 : ℂ) δ, σ (z, ζ) ≠ 0

omit [FiniteDimensional ℂ E] in
/-- Every point of the closed polydisc of parameters satisfies the conditions `Good`. -/
private theorem IsPolydisc.good (h : IsPolydisc σ R δ) {z : E} (hz : z ∈ closedBall (0 : E) R) :
    Good σ δ z :=
  ⟨h.hol z hz, h.ne_zero z hz⟩

omit [FiniteDimensional ℂ E] in
/-- The conditions `Good` hold in a neighbourhood of each point where they hold. -/
private theorem eventually_good {z : E} (hz : Good σ δ z) : ∀ᶠ y in 𝓝 z, Good σ δ y := by
  have han : ∀ᶠ y in 𝓝 z, ∀ ζ ∈ closedBall (0 : ℂ) δ, AnalyticAt ℂ σ (y, ζ) :=
    (isCompact_closedBall (0 : ℂ) δ).eventually_forall_of_forall_eventually fun ζ hζ ↦
      (isOpen_analyticAt ℂ σ).eventually_mem (hz.1 ζ hζ)
  have hne : ∀ᶠ y in 𝓝 z, ∀ ζ ∈ sphere (0 : ℂ) δ, σ (y, ζ) ≠ 0 :=
    (isCompact_sphere (0 : ℂ) δ).eventually_forall_of_forall_eventually fun ζ hζ ↦
      (hz.1 ζ (sphere_subset_closedBall hζ)).continuousAt.eventually_ne (hz.2 ζ hζ)
  exact han.and hne

omit [FiniteDimensional ℂ E] in
/-- The slice `w ↦ σ (z, w)` is holomorphic near the closed disc. -/
private theorem analyticOnNhd_slice {z : E} (hz : Good σ δ z) :
    AnalyticOnNhd ℂ (fun w ↦ σ (z, w)) (closedBall 0 δ) :=
  fun w hw ↦ (hz.1 w hw).curry_right

/-- The elementary symmetric functions of the zeros of `σ (z, ·)` are analytic in `z`, by
Newton's identities. -/
private theorem analyticAt_esymm {z : E} (hz : Good σ δ z) (k : ℕ) :
    AnalyticAt ℂ (fun y ↦ (zeros σ δ y).esymm k) z := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Multiset.esymm, Multiset.powersetCard_zero_left, Multiset.map_singleton,
        Multiset.prod_zero, Multiset.sum_singleton]
      exact analyticAt_const
    have hp : ∀ m : ℕ, AnalyticAt ℂ (fun y ↦ ((zeros σ δ y).map (· ^ m)).sum) z := fun m ↦ by
      refine TauCeti.analyticAt_iff_eventually_differentiableAt_of_finiteDimensional.2 ?_
      filter_upwards [eventually_good hz] with y hy
      exact TauCeti.Contour.differentiableAt_sum_map_pow_zeroMultiset hy.1 hy.2 m
    have heq : (fun y ↦ (zeros σ δ y).esymm k) = fun y ↦ (k : ℂ)⁻¹ * ((-1) ^ (k + 1) *
        ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
          (-1) ^ a.1 * (zeros σ δ y).esymm a.1 * ((zeros σ δ y).map (· ^ a.2)).sum) := by
      funext y
      rw [← Multiset.mul_esymm_eq_sum, inv_mul_cancel_left₀]
      exact_mod_cast hk.ne'
    rw [heq]
    refine analyticAt_const.mul (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun a ha ↦ ?_))
    exact (analyticAt_const.mul (ih a.1 (Finset.mem_filter.1 ha).2)).mul (hp a.2)

omit [FiniteDimensional ℂ E] in
/-- Near a point of the parameter ball the number of zeros of `σ (z, ·)` is the degree. -/
private theorem eventually_card (h : IsPolydisc σ R δ) {z : E} (hz : z ∈ closedBall (0 : E) R) :
    ∀ᶠ y in 𝓝 z, (zeros σ δ y).card = degree σ δ := by
  obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_good (h.good hz))
  have h0 : (0 : E) ∈ closedBall (0 : E) R := mem_closedBall_self h.R_pos.le
  have hz0 : (zeros σ δ z).card = degree σ δ :=
    TauCeti.Contour.card_zeroMultiset_eq_of_isPreconnected
      (convex_closedBall (0 : E) R).isPreconnected (fun x hx ↦ h.hol x hx)
      (fun x hx ↦ h.ne_zero x hx) hz h0
  filter_upwards [ball_mem_nhds z hε] with y hy
  rw [← hz0]
  exact TauCeti.Contour.card_zeroMultiset_eq_of_isPreconnected
    (convex_ball z ε).isPreconnected (fun x hx ↦ (hsub x hx).1) (fun x hx ↦ (hsub x hx).2) hy
    (mem_ball_self hε)

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
/-- The expansion of the Weierstrass polynomial in powers of `w`, when its degree is the expected
one. -/
private theorem poly_eq_sum (z : E) (hz : (zeros σ δ z).card = degree σ δ) (w : ℂ) :
    poly σ δ z w = ∑ j ∈ Finset.range (degree σ δ + 1), coeff σ δ j z * w ^ j := by
  set p : Polynomial ℂ := ((zeros σ δ z).map fun a ↦ Polynomial.X - Polynomial.C a).prod with hp
  have hdeg : p.natDegree = degree σ δ := by
    rw [hp, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, hz]
  have heval : p.eval w = poly σ δ z w := by
    rw [hp, Polynomial.eval_multiset_prod, Multiset.map_map, poly]
    congr 1
    exact Multiset.map_congr rfl fun a _ ↦ by simp
  rw [← heval, Polynomial.eval_eq_sum_range, hdeg]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ (zeros σ δ z).card := by
    rw [hz]; exact Finset.mem_range_succ_iff.1 hj
  rw [hp, Multiset.prod_X_sub_C_coeff _ hj', hz, coeff]

/-- The coefficients of the Weierstrass polynomial are analytic. -/
private theorem analyticAt_coeff {z : E} (hz : Good σ δ z) (j : ℕ) :
    AnalyticAt ℂ (coeff σ δ j) z :=
  analyticAt_const.mul (analyticAt_esymm hz _)

/-- The Weierstrass polynomial is analytic in both variables. -/
private theorem analyticAt_poly (h : IsPolydisc σ R δ) {z : E} (hz : z ∈ closedBall (0 : E) R)
    (w : ℂ) : AnalyticAt ℂ (fun p : E × ℂ ↦ poly σ δ p.1 p.2) (z, w) := by
  have hsum : AnalyticAt ℂ (fun p : E × ℂ ↦
      ∑ j ∈ Finset.range (degree σ δ + 1), coeff σ δ j p.1 * p.2 ^ j) (z, w) :=
    Finset.analyticAt_fun_sum _ fun j _ ↦
      ((analyticAt_coeff (h.good hz) j).comp_of_eq analyticAt_fst rfl).mul (analyticAt_snd.pow j)
  refine hsum.congr ?_
  filter_upwards [(continuous_fst.tendsto (z, w)).eventually (eventually_card h hz)] with p hp
  exact (poly_eq_sum p.1 hp p.2).symm

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
/-- The zeros counted in `zeros σ δ z` lie in the open disc. -/
private theorem norm_lt_of_mem_zeros {z : E} {a : ℂ} (ha : a ∈ zeros σ δ z) : ‖a‖ < δ := by
  simpa using AnalyticOnNhd.mem_of_mem_zeroMultiset ha

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
/-- The Weierstrass polynomial does not vanish outside the open disc. -/
private theorem poly_ne_zero (z : E) {ζ : ℂ} (hζ : δ ≤ ‖ζ‖) : poly σ δ z ζ ≠ 0 := by
  refine Multiset.prod_ne_zero fun h ↦ ?_
  obtain ⟨a, ha, h0⟩ := Multiset.mem_map.1 h
  rw [sub_eq_zero.1 h0] at hζ
  exact (norm_lt_of_mem_zeros ha).not_ge hζ

omit [FiniteDimensional ℂ E] in
/-- `σ(z, ·)` is the Weierstrass polynomial times a function without zeros. -/
private theorem exists_factor (h : IsPolydisc σ R δ) {z : E} (hz : z ∈ closedBall (0 : E) R) :
    ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u (closedBall 0 δ) ∧ (∀ w ∈ closedBall (0 : ℂ) δ, u w ≠ 0) ∧
      ∀ w, σ (z, w) = poly σ δ z w * u w := by
  classical
  have hg := analyticOnNhd_slice (h.good hz)
  have hs := h.ne_zero z hz
  set Z := zeros σ δ z
  have hZb : ∀ x ∈ Z.toFinset, x ∈ closedBall (0 : ℂ) δ := fun x hx ↦ by
    rw [mem_closedBall_zero_iff]
    exact (norm_lt_of_mem_zeros (Multiset.mem_toFinset.1 hx)).le
  obtain ⟨u, hu, hfac⟩ := hg.exists_eq_prod_pow_smul Z.toFinset (fun x ↦ Z.count x)
    fun x hx ↦ (hg.analyticOrderAt_eq_count_zeroMultiset hs (hZb x hx)).ge
  have hpoly : ∀ w, poly σ δ z w = ∏ x ∈ Z.toFinset, (w - x) ^ Z.count x := fun w ↦
    Finset.prod_multiset_map_count _ _
  refine ⟨u, hu, fun w hw h0 ↦ ?_, fun w ↦ by rw [hpoly]; exact hfac w⟩
  have hw' := hg.analyticOrderAt_eq_count_zeroMultiset hs hw
  change analyticOrderAt (fun w ↦ σ (z, w)) w = (Z.count w : ℕ∞) at hw'
  have hPan : AnalyticAt ℂ (fun w ↦ ∏ x ∈ Z.toFinset, (w - x) ^ Z.count x) w :=
    Finset.analyticAt_fun_prod _ fun x _ ↦ by fun_prop
  have hPord : analyticOrderAt (fun w ↦ ∏ x ∈ Z.toFinset, (w - x) ^ Z.count x) w =
      (Z.count w : ℕ∞) := by
    rw [hPan.analyticOrderAt_eq_natCast]
    refine ⟨fun y ↦ ∏ x ∈ Z.toFinset.erase w, (y - x) ^ Z.count x,
      Finset.analyticAt_fun_prod _ fun x _ ↦ by fun_prop, ?_, Eventually.of_forall fun y ↦ ?_⟩
    · exact Finset.prod_ne_zero_iff.2 fun x hx ↦
        pow_ne_zero _ (sub_ne_zero.2 (Finset.ne_of_mem_erase hx).symm)
    · by_cases hwZ : w ∈ Z.toFinset
      · rw [smul_eq_mul, Finset.mul_prod_erase _ (fun x ↦ (y - x) ^ Z.count x) hwZ]
      · rw [Finset.erase_eq_of_notMem hwZ,
          Multiset.count_eq_zero.2 (mt Multiset.mem_toFinset.2 hwZ), pow_zero, one_smul]
  have hfe : (fun w ↦ σ (z, w)) = (fun w ↦ ∏ x ∈ Z.toFinset, (w - x) ^ Z.count x) • u :=
    funext hfac
  rw [hfe, analyticOrderAt_smul hPan (hu w hw), hPord] at hw'
  have h0' : analyticOrderAt u w = 0 := by
    have := (WithTop.add_left_cancel (ENat.natCast_ne_top (Z.count w)))
      (hw'.trans (add_zero _).symm)
    exact this
  exact (hu w hw).analyticOrderAt_eq_zero.1 h0' h0

/-- The quotient of the integral formula. -/
private def cauchyDiv (σ : E × ℂ → ℂ) (δ : ℝ) (s : E × ℂ → ℂ) (p : E × ℂ) : ℂ :=
  (2 * π * I)⁻¹ * ∮ ζ in C(0, δ), s (p.1, ζ) / poly σ δ p.1 ζ / (ζ - p.2)

/-- The quotient given by the Cauchy integral is analytic in both variables. -/
private theorem analyticAt_cauchyDiv (h : IsPolydisc σ R δ) {s : E × ℂ → ℂ} (hs : Hol R δ s)
    {p : E × ℂ} (hz : p.1 ∈ closedBall (0 : E) R) (hw : ‖p.2‖ < δ) :
    AnalyticAt ℂ (cauchyDiv σ δ s) p := by
  refine analyticAt_const.mul (TauCeti.analyticAt_circleIntegral
    (f := fun q : (E × ℂ) × ℂ ↦ s (q.1.1, q.2) / poly σ δ q.1.1 q.2 / (q.2 - q.1.2))
    fun ζ hζ ↦ ?_)
  rw [abs_of_pos h.δ_pos] at hζ
  have hζ' : ‖ζ‖ = δ := by simpa using hζ
  have hmap : AnalyticAt ℂ (fun q : (E × ℂ) × ℂ ↦ (q.1.1, q.2)) (p, ζ) :=
    (((ContinuousLinearMap.fst ℂ E ℂ).comp (ContinuousLinearMap.fst ℂ (E × ℂ) ℂ)).prod
      (ContinuousLinearMap.snd ℂ (E × ℂ) ℂ)).analyticAt _
  have h1 : AnalyticAt ℂ (fun q : (E × ℂ) × ℂ ↦ s (q.1.1, q.2)) (p, ζ) :=
    (hs _ hz ζ (sphere_subset_closedBall hζ)).comp_of_eq hmap rfl
  have h2 : AnalyticAt ℂ (fun q : (E × ℂ) × ℂ ↦ poly σ δ q.1.1 q.2) (p, ζ) :=
    (analyticAt_poly h hz ζ).comp_of_eq hmap rfl
  have h3 : AnalyticAt ℂ (fun q : (E × ℂ) × ℂ ↦ q.2 - q.1.2) (p, ζ) :=
    analyticAt_snd.sub (analyticAt_snd.comp_of_eq analyticAt_fst rfl)
  have h4 : ζ - p.2 ≠ 0 := sub_ne_zero.2 fun h0 ↦ by
    rw [show ζ = p.2 from h0] at hζ'
    exact hw.ne hζ'
  exact (h1.fun_div h2 (poly_ne_zero (σ := σ) p.1 hζ'.ge)).fun_div h3 h4

omit [FiniteDimensional ℂ E] in
/-- The slice of a holomorphic function is continuous on the closed disc. -/
private theorem continuousOn_slice {s : E × ℂ → ℂ} (hs : Hol R δ s) {z : E}
    (hz : z ∈ closedBall (0 : E) R) : ContinuousOn (fun ζ ↦ s (z, ζ)) (closedBall 0 δ) :=
  fun ζ hζ ↦ ((hs z hz ζ hζ).curry_right).continuousAt.continuousWithinAt

/-- The integrand of the coefficients of the remainder is continuous on the circle. -/
private theorem continuousOn_integrand (h : IsPolydisc σ R δ) {s : E × ℂ → ℂ} (hs : Hol R δ s)
    {z : E} (hz : z ∈ closedBall (0 : E) R) (n : ℕ) :
    ContinuousOn (fun ζ ↦ s (z, ζ) * ζ ^ n / poly σ δ z ζ) (sphere 0 δ) := by
  refine (((continuousOn_slice hs hz).mono sphere_subset_closedBall).mul
    (continuous_pow n).continuousOn).div ?_ fun ζ hζ ↦ poly_ne_zero _ ?_
  · exact fun ζ _ ↦ (analyticAt_poly h hz ζ).curry_right.continuousAt.continuousWithinAt
  · exact (mem_sphere_zero_iff_norm.1 hζ).ge

/-- The coefficients of the remainder are holomorphic. -/
theorem analyticAt_remCoeff (h : IsPolydisc σ R δ) {s : E × ℂ → ℂ} (hs : Hol R δ s) (i : ℕ)
    {z : E} (hz : z ∈ closedBall (0 : E) R) : AnalyticAt ℂ (remCoeff σ δ s i) z := by
  refine Finset.analyticAt_fun_sum _ fun j _ ↦ ?_
  split_ifs
  swap
  · exact analyticAt_const
  refine (analyticAt_coeff (h.good hz) j).mul (analyticAt_const.mul
    (TauCeti.analyticAt_circleIntegral
      (f := fun q : E × ℂ ↦ s q * q.2 ^ (j - 1 - i) / poly σ δ q.1 q.2) fun ζ hζ ↦ ?_))
  rw [abs_of_pos h.δ_pos] at hζ
  exact ((hs z hz ζ (sphere_subset_closedBall hζ)).mul (analyticAt_snd.pow _)).fun_div
    (analyticAt_poly h hz ζ) (poly_ne_zero _ (mem_sphere_zero_iff_norm.1 hζ).ge)

/-- The remainder is additive in the function. -/
theorem remCoeff_add (h : IsPolydisc σ R δ) {s t : E × ℂ → ℂ} (hs : Hol R δ s) (ht : Hol R δ t)
    (i : ℕ) {z : E} (hz : z ∈ closedBall (0 : E) R) :
    remCoeff σ δ (s + t) i z = remCoeff σ δ s i z + remCoeff σ δ t i z := by
  simp only [remCoeff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  swap
  · rw [add_zero]
  rw [← mul_add, ← mul_add, ← circleIntegral.integral_add
    ((continuousOn_integrand h hs hz _).circleIntegrable h.δ_pos.le)
    ((continuousOn_integrand h ht hz _).circleIntegrable h.δ_pos.le)]
  congr 3
  funext ζ
  simp only [Pi.add_apply]
  ring

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
/-- The remainder commutes with the multiplication by constants. -/
theorem remCoeff_smul (c : ℂ) (s : E × ℂ → ℂ) (i : ℕ) (z : E) :
    remCoeff σ δ (c • s) i z = c * remCoeff σ δ s i z := by
  simp only [remCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  swap
  · rw [mul_zero]
  have : (∮ ζ in C(0, δ), (c • s) (z, ζ) * ζ ^ (j - 1 - i) / poly σ δ z ζ) =
      c * ∮ ζ in C(0, δ), s (z, ζ) * ζ ^ (j - 1 - i) / poly σ δ z ζ := by
    rw [← smul_eq_mul, ← circleIntegral.integral_smul]
    congr 1
    funext ζ
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [this]
  ring

/-- The Cauchy integral formula on the disc of radius `δ`. -/
private theorem cauchy {f : ℂ → ℂ} {w : ℂ} (hw : ‖w‖ < δ)
    (hf : ∀ ζ ∈ closedBall (0 : ℂ) δ, DifferentiableAt ℂ f ζ) :
    (2 * π * I)⁻¹ * ∮ ζ in C(0, δ), f ζ / (ζ - w) = f w := by
  have h := DiffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
    (R := δ) (c := 0) (w := w) (f := f) ?_ (mem_ball_zero_iff.2 hw)
  · simpa only [smul_eq_mul, div_eq_inv_mul] using h
  refine DifferentiableOn.diffContOnCl fun ζ hζ ↦ (hf ζ ?_).differentiableWithinAt
  exact closure_ball_subset_closedBall hζ

/-- The division identity for a fixed value of the parameter. -/
private theorem sub_cauchyDiv_mul_poly (h : IsPolydisc σ R δ) {s : E × ℂ → ℂ} (hs : Hol R δ s)
    {z : E} (hz : z ∈ closedBall (0 : E) R) {w : ℂ} (hw : ‖w‖ < δ) :
    s (z, w) - cauchyDiv σ δ s (z, w) * poly σ δ z w =
      ∑ i ∈ Finset.range (degree σ δ), remCoeff σ δ s i z * w ^ i := by
  set d := degree σ δ with hd
  have hcard : (zeros σ δ z).card = degree σ δ := (eventually_card h hz).self_of_nhds
  have hne : ∀ ζ ∈ sphere (0 : ℂ) δ, ζ - w ≠ 0 := fun ζ hζ h0 ↦ by
    rw [sub_eq_zero.1 h0, mem_sphere_zero_iff_norm] at hζ
    exact hw.ne hζ
  have hPne : ∀ ζ ∈ sphere (0 : ℂ) δ, poly σ δ z ζ ≠ 0 := fun ζ hζ ↦
    poly_ne_zero _ (mem_sphere_zero_iff_norm.1 hζ).ge
  have hsw : s (z, w) = (2 * π * I)⁻¹ * ∮ ζ in C(0, δ), s (z, ζ) / (ζ - w) :=
    (cauchy (f := fun ζ ↦ s (z, ζ)) hw fun ζ hζ ↦
      (hs z hz ζ hζ).curry_right.differentiableAt).symm
  have hcont : ContinuousOn (fun ζ ↦ s (z, ζ) / (ζ - w)) (sphere 0 δ) :=
    ((continuousOn_slice hs hz).mono sphere_subset_closedBall).div
      (by fun_prop) hne
  have hcont' : ContinuousOn (fun ζ ↦ s (z, ζ) / poly σ δ z ζ / (ζ - w) * poly σ δ z w)
      (sphere 0 δ) := by
    have := continuousOn_integrand h hs hz 0
    simp only [pow_zero, mul_one] at this
    exact (this.div (by fun_prop) hne).mul continuousOn_const
  -- the integral of the difference
  have hint : (∮ ζ in C(0, δ), s (z, ζ) / (ζ - w)) -
      (∮ ζ in C(0, δ), s (z, ζ) / poly σ δ z ζ / (ζ - w)) * poly σ δ z w =
      ∮ ζ in C(0, δ), ∑ j ∈ Finset.range (d + 1), ∑ i ∈ Finset.range j,
        coeff σ δ j z * w ^ i * (s (z, ζ) * ζ ^ (j - 1 - i) / poly σ δ z ζ) := by
    have hsm : (∮ ζ in C(0, δ), s (z, ζ) / poly σ δ z ζ / (ζ - w)) * poly σ δ z w =
        ∮ ζ in C(0, δ), s (z, ζ) / poly σ δ z ζ / (ζ - w) * poly σ δ z w := by
      rw [mul_comm, ← smul_eq_mul, ← circleIntegral.integral_smul]
      simp only [smul_eq_mul, mul_comm]
    rw [hsm, ← circleIntegral.integral_sub (hcont.circleIntegrable h.δ_pos.le)
      (hcont'.circleIntegrable h.δ_pos.le)]
    refine circleIntegral.integral_congr h.δ_pos.le fun ζ hζ ↦ ?_
    have hdiff : poly σ δ z ζ - poly σ δ z w =
        (∑ j ∈ Finset.range (d + 1), coeff σ δ j z * ∑ i ∈ Finset.range j,
          w ^ i * ζ ^ (j - 1 - i)) * (ζ - w) := by
      rw [poly_eq_sum z hcard, poly_eq_sum z hcard, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have := geom_sum₂_mul w ζ j
      rw [← mul_sub, mul_assoc]
      congr 1
      linear_combination this
    have key : s (z, ζ) / (ζ - w) - s (z, ζ) / poly σ δ z ζ / (ζ - w) * poly σ δ z w =
        s (z, ζ) / poly σ δ z ζ * ∑ j ∈ Finset.range (d + 1), coeff σ δ j z *
          ∑ i ∈ Finset.range j, w ^ i * ζ ^ (j - 1 - i) := by
      have h1 := hPne ζ hζ
      have h2 := hne ζ hζ
      field_simp
      rw [hdiff]
      ring
    refine key.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum : (∮ ζ in C(0, δ), ∑ j ∈ Finset.range (d + 1), ∑ i ∈ Finset.range j,
        coeff σ δ j z * w ^ i * (s (z, ζ) * ζ ^ (j - 1 - i) / poly σ δ z ζ)) =
      ∑ j ∈ Finset.range (d + 1), ∑ i ∈ Finset.range j,
        coeff σ δ j z * w ^ i * ∮ ζ in C(0, δ), s (z, ζ) * ζ ^ (j - 1 - i) / poly σ δ z ζ := by
    have hci' : ∀ j i : ℕ, CircleIntegrable (fun ζ ↦
        coeff σ δ j z * w ^ i * (s (z, ζ) * ζ ^ (j - 1 - i) / poly σ δ z ζ)) 0 δ := fun j i ↦
      (continuousOn_const.mul (continuousOn_integrand h hs hz _)).circleIntegrable h.δ_pos.le
    rw [circleIntegral.integral_fun_sum fun j _ ↦ CircleIntegrable.fun_sum _ fun i _ ↦ hci' j i]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [circleIntegral.integral_fun_sum fun i _ ↦ hci' j i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_eq_mul (coeff σ δ j z * w ^ i), ← circleIntegral.integral_smul]
    simp only [smul_eq_mul]
  have hrem : ∑ i ∈ Finset.range d, remCoeff σ δ s i z * w ^ i =
      (2 * π * I)⁻¹ * ∑ j ∈ Finset.range (d + 1), ∑ i ∈ Finset.range j,
        coeff σ δ j z * w ^ i * ∮ ζ in C(0, δ), s (z, ζ) * ζ ^ (j - 1 - i) / poly σ δ z ζ := by
    simp only [remCoeff, Finset.sum_mul, ← hd]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjd : j ≤ d := Finset.mem_range_succ_iff.1 hj
    have hfil : (Finset.range d).filter (fun i ↦ i < j) = Finset.range j := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [Finset.mul_sum, ← hfil, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · ring
    · rw [zero_mul]
  rw [hrem, ← hsum, ← hint, cauchyDiv, hsw]
  ring

/-- **Weierstrass division.** A holomorphic function is a multiple of `σ` plus the polynomial in
the last variable with the coefficients `remCoeff`. -/
theorem exists_div (h : IsPolydisc σ R δ) {s : E × ℂ → ℂ} (hs : Hol R δ s) :
    ∃ q : E × ℂ → ℂ, (∀ p ∈ ball (0 : E) R ×ˢ ball (0 : ℂ) δ, AnalyticAt ℂ q p) ∧
      ∀ p ∈ ball (0 : E) R ×ˢ ball (0 : ℂ) δ,
        s p = q p * σ p + ∑ i ∈ Finset.range (degree σ δ), remCoeff σ δ s i p.1 * p.2 ^ i := by
  refine ⟨fun p ↦ cauchyDiv σ δ s p / cauchyDiv σ δ σ p, ?_⟩
  have key : ∀ p ∈ ball (0 : E) R ×ˢ ball (0 : ℂ) δ,
      cauchyDiv σ δ σ p ≠ 0 ∧ σ p = poly σ δ p.1 p.2 * cauchyDiv σ δ σ p := by
    intro p hp
    have hz := ball_subset_closedBall hp.1
    have hw : ‖p.2‖ < δ := mem_ball_zero_iff.1 hp.2
    obtain ⟨u, hu, hu0, hfac⟩ := exists_factor h hz
    have heq : cauchyDiv σ δ σ p = u p.2 := by
      rw [← cauchy (f := u) hw fun ζ hζ ↦ (hu ζ hζ).differentiableAt, cauchyDiv]
      congr 1
      refine circleIntegral.integral_congr h.δ_pos.le fun ζ hζ ↦ ?_
      have : poly σ δ p.1 ζ ≠ 0 := poly_ne_zero _ (mem_sphere_zero_iff_norm.1 hζ).ge
      change σ (p.1, ζ) / poly σ δ p.1 ζ / (ζ - p.2) = u ζ / (ζ - p.2)
      rw [hfac, mul_div_cancel_left₀ _ this]
    rw [heq]
    exact ⟨hu0 _ (ball_subset_closedBall hp.2), hfac p.2⟩
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hz := ball_subset_closedBall hp.1
    have hw : ‖p.2‖ < δ := mem_ball_zero_iff.1 hp.2
    exact (analyticAt_cauchyDiv h hs hz hw).fun_div (analyticAt_cauchyDiv h h.hol hz hw)
      (key p hp).1
  · obtain ⟨h0, hσp⟩ := key p hp
    have := sub_cauchyDiv_mul_poly h hs (ball_subset_closedBall hp.1)
      (mem_ball_zero_iff.1 hp.2)
    simp only [Prod.mk.eta] at this
    rw [← this]
    have e : cauchyDiv σ δ s p / cauchyDiv σ δ σ p * σ p =
        cauchyDiv σ δ s p * poly σ δ p.1 p.2 := by
      set c := cauchyDiv σ δ σ p
      rw [hσp]
      field_simp
    rw [e]
    ring

omit [FiniteDimensional ℂ E] in
/-- The remainder of a multiple of `σ` vanishes. -/
theorem remCoeff_mul_eq_zero (h : IsPolydisc σ R δ) {q : E × ℂ → ℂ} (hq : Hol R δ q) (i : ℕ)
    {z : E} (hz : z ∈ closedBall (0 : E) R) : remCoeff σ δ (q * σ) i z = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs
  swap
  · rfl
  obtain ⟨u, hu, -, hfac⟩ := exists_factor h hz
  have hd : ∀ ζ ∈ closedBall (0 : ℂ) δ,
      DifferentiableAt ℂ (fun ζ ↦ q (z, ζ) * u ζ * ζ ^ (j - 1 - i)) ζ := fun ζ hζ ↦
    ((hq z hz ζ hζ).curry_right.differentiableAt.mul (hu ζ hζ).differentiableAt).mul
      (differentiableAt_pow _)
  have h0 : (∮ ζ in C(0, δ), (q * σ) (z, ζ) * ζ ^ (j - 1 - i) / poly σ δ z ζ) = 0 := by
    have : (∮ ζ in C(0, δ), (q * σ) (z, ζ) * ζ ^ (j - 1 - i) / poly σ δ z ζ) =
        ∮ ζ in C(0, δ), q (z, ζ) * u ζ * ζ ^ (j - 1 - i) := by
      refine circleIntegral.integral_congr h.δ_pos.le fun ζ hζ ↦ ?_
      have : poly σ δ z ζ ≠ 0 := poly_ne_zero _ (mem_sphere_zero_iff_norm.1 hζ).ge
      change q (z, ζ) * σ (z, ζ) * ζ ^ (j - 1 - i) / poly σ δ z ζ = _
      rw [hfac]
      field_simp
    rw [this]
    exact circleIntegral_eq_zero_of_differentiable_on_off_countable h.δ_pos.le countable_empty
      (fun ζ hζ ↦ (hd ζ hζ).continuousAt.continuousWithinAt)
      fun ζ hζ ↦ hd ζ (ball_subset_closedBall hζ.1)
  rw [h0, mul_zero, mul_zero]

/-- **The bound of the remainder**: it is controlled by the values of `s - q σ` on the
distinguished circle, for any holomorphic `q`. -/
theorem exists_norm_remCoeff_le (h : IsPolydisc σ R δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s q : E × ℂ → ℂ, Hol R δ s → Hol R δ q → ∀ M : ℝ, 0 ≤ M →
      (∀ z ∈ closedBall (0 : E) R, ∀ ζ ∈ sphere (0 : ℂ) δ, ‖s (z, ζ) - q (z, ζ) * σ (z, ζ)‖ ≤ M) →
        ∀ i, ∀ z ∈ closedBall (0 : E) R, ‖remCoeff σ δ s i z‖ ≤ C * M := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  set d := degree σ δ
  have hK : IsCompact (closedBall (0 : E) R ×ˢ sphere (0 : ℂ) δ) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hPc : ContinuousOn (fun p : E × ℂ ↦ (poly σ δ p.1 p.2)⁻¹)
      (closedBall (0 : E) R ×ˢ sphere (0 : ℂ) δ) := fun p hp ↦
    (((analyticAt_poly h hp.1 p.2).continuousAt).inv₀
      (poly_ne_zero _ (mem_sphere_zero_iff_norm.1 hp.2).ge)).continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hPc
  have hco : ∀ j : ℕ, ∃ A : ℝ, ∀ z ∈ closedBall (0 : E) R, ‖coeff σ δ j z‖ ≤ A := fun j ↦
    (isCompact_closedBall _ _).exists_bound_of_continuousOn fun z hz ↦
      (analyticAt_coeff (h.good hz) j).continuousAt.continuousWithinAt
  choose A hA using hco
  set D : ℝ := max 1 δ ^ d
  refine ⟨∑ j ∈ Finset.range (d + 1), |A j| * (δ * (|B| * D)),
    Finset.sum_nonneg fun j _ ↦ by
      have := h.δ_pos.le
      positivity, fun s q hs hq M hM hbd i z hz ↦ ?_⟩
  have hqσ : Hol R δ (q * σ) := fun y hy ζ hζ ↦ (hq y hy ζ hζ).mul (h.hol y hy ζ hζ)
  have hdiff : Hol R δ (s - q * σ) := fun y hy ζ hζ ↦ (hs y hy ζ hζ).sub (hqσ y hy ζ hζ)
  have heq : remCoeff σ δ s i z = remCoeff σ δ (s - q * σ) i z := by
    have := remCoeff_add h hdiff hqσ i hz
    rw [sub_add_cancel, remCoeff_mul_eq_zero h hq i hz, add_zero] at this
    exact this
  rw [heq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hδ := h.δ_pos.le
  have hpos : 0 ≤ |A j| * (δ * (|B| * D)) * M := by positivity
  split_ifs
  swap
  · rwa [norm_zero]
  have hint : ‖(2 * π * I)⁻¹ * ∮ ζ in C(0, δ),
      (s - q * σ) (z, ζ) * ζ ^ (j - 1 - i) / poly σ δ z ζ‖ ≤ δ * (M * D * |B|) := by
    rw [← smul_eq_mul]
    refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hδ fun ζ hζ ↦ ?_
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
    refine mul_le_mul (mul_le_mul (hbd z hz ζ hζ) ?_ (by positivity) hM)
      ((hB (z, ζ) ⟨hz, hζ⟩).trans (le_abs_self _)) (norm_nonneg _) (by positivity)
    rw [mem_sphere_zero_iff_norm.1 hζ]
    refine (pow_le_pow_left₀ hδ (le_max_right 1 δ) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) ?_)
    have := Finset.mem_range_succ_iff.1 hj
    omega
  rw [norm_mul]
  refine (mul_le_mul ((hA j z hz).trans (le_abs_self _)) hint (norm_nonneg _)
    (abs_nonneg _)).trans (le_of_eq (by ring))

end FM.Weierstrass
