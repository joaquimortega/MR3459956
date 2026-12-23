/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
import TauCeti.Analysis.Analytic.ExtractZeros

/-!
# Jets of holomorphic functions and the Schwarz lemma

The Taylor polynomial of degree `< T` of a function of `m` variables lies in a space of dimension
at most `T ^ m`, and a bounded holomorphic function whose Taylor polynomial vanishes satisfies
the Schwarz lemma of order `T`.
-/

@[expose] public noncomputable section

open Metric Set Filter
open scoped Topology Nat

namespace FM

variable {m : ℕ}

/-- The polynomials with all the partial degrees `< T`. -/
def polySpace (m T : ℕ) : Submodule ℂ ((Fin m → ℂ) → ℂ) :=
  Submodule.span ℂ (range fun β : Fin m → Fin T ↦ fun v ↦ ∏ k, v k ^ (β k : ℕ))

/-- The space `polySpace m T` is finite-dimensional. -/
instance (m T : ℕ) : FiniteDimensional ℂ (polySpace m T) :=
  FiniteDimensional.span_of_finite ℂ (finite_range _)

/-- The dimension of `polySpace`. -/
theorem finrank_polySpace_le (m T : ℕ) : Module.finrank ℂ (polySpace m T) ≤ T ^ m := by
  refine (finrank_range_le_card (R := ℂ)
    (fun β : Fin m → Fin T ↦ fun v : Fin m → ℂ ↦ ∏ k, v k ^ (β k : ℕ))).trans ?_
  simp

/-- The Taylor polynomial of degree `< T` at the origin. -/
def jet (T : ℕ) (a : (Fin m → ℂ) → ℂ) (v : Fin m → ℂ) : ℂ :=
  ∑ j ∈ Finset.range T, (j ! : ℂ)⁻¹ * iteratedFDeriv ℂ j a 0 fun _ ↦ v

/-- The Taylor polynomial lies in `polySpace`. -/
theorem jet_mem (T : ℕ) (a : (Fin m → ℂ) → ℂ) : jet T a ∈ polySpace m T := by
  have heq : jet T a = ∑ j ∈ Finset.range T, ∑ r : Fin j → Fin m,
      ((j ! : ℂ)⁻¹ * iteratedFDeriv ℂ j a 0 fun i ↦ Pi.single (r i) 1) •
        fun v : Fin m → ℂ ↦ ∏ i, v (r i) := by
    funext v
    simp only [jet, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hv : (fun _ : Fin j ↦ v) =
        fun _ : Fin j ↦ ∑ k, v k • (Pi.single k 1 : Fin m → ℂ) := by
      funext _
      exact pi_eq_sum_univ' v
    rw [hv, ← ContinuousMultilinearMap.coe_coe, MultilinearMap.map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    simp only [RingHom.id_apply]
    ring
  rw [heq]
  refine Submodule.sum_mem _ fun j hj ↦ Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
  have hc : ∀ k, (Finset.univ.filter fun i ↦ r i = k).card < T := fun k ↦
    ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin j)).trans_lt (Finset.mem_range.1 hj)
  refine Submodule.subset_span ⟨fun k ↦ ⟨_, hc k⟩, ?_⟩
  funext v
  change ∏ k, v k ^ (Finset.univ.filter fun i ↦ r i = k).card = ∏ i, v (r i)
  rw [← Finset.prod_fiberwise' Finset.univ r v]
  exact Finset.prod_congr rfl fun k _ ↦ (Finset.prod_const _).symm

/-- The Taylor polynomial is additive. -/
theorem jet_add (T : ℕ) {a b : (Fin m → ℂ) → ℂ} (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0) :
    jet T (a + b) = jet T a + jet T b := by
  funext v
  simp only [jet, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedFDeriv_add_apply ha.contDiffAt hb.contDiffAt, add_apply, mul_add]

/-- The Taylor polynomial commutes with the multiplication by constants. -/
theorem jet_smul (T : ℕ) (c : ℂ) {a : (Fin m → ℂ) → ℂ} (ha : AnalyticAt ℂ a 0) :
    jet T (c • a) = c • jet T a := by
  funext v
  simp only [jet, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedFDeriv_const_smul_apply ha.contDiffAt, smul_apply, smul_eq_mul]
  ring

/-- Jets only depend on the germ. -/
theorem jet_congr (T : ℕ) {a b : (Fin m → ℂ) → ℂ} (h : a =ᶠ[𝓝 0] b) : jet T a = jet T b := by
  funext v
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(h.iteratedFDeriv ℂ j).self_of_nhds]

/-- The derivatives at `0` of `t ↦ a (t z)` are the values of the iterated derivatives of `a`
on `z`. -/
private theorem iteratedDeriv_line {a : (Fin m → ℂ) → ℂ} (ha : AnalyticAt ℂ a 0) (z : Fin m → ℂ)
    (j : ℕ) :
    iteratedDeriv j (fun t : ℂ ↦ a (t • z)) 0 = iteratedFDeriv ℂ j a 0 fun _ ↦ z := by
  let L : ℂ →L[ℂ] (Fin m → ℂ) := (ContinuousLinearMap.id ℂ ℂ).smulRight z
  have hL : (fun t : ℂ ↦ a (t • z)) = a ∘ L := rfl
  obtain ⟨u, hu, hau⟩ := ha.exists_mem_nhds_analyticOnNhd
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hu
  have h0 : L 0 = 0 := map_zero _
  have hc : ContDiffOn ℂ j a (ball 0 ε) := (hau.mono hsub).contDiffOn
    isOpen_ball.uniqueDiffOn
  have ho : IsOpen (L ⁻¹' ball 0 ε) := isOpen_ball.preimage L.continuous
  have hmem : (0 : ℂ) ∈ L ⁻¹' ball 0 ε := by
    rw [mem_preimage, h0]; exact mem_ball_self hε
  have := L.iteratedFDerivWithin_comp_right (i := j) hc isOpen_ball.uniqueDiffOn ho.uniqueDiffOn
    (x := 0) hmem le_rfl
  rw [iteratedFDerivWithin_of_isOpen j ho hmem,
    iteratedFDerivWithin_of_isOpen j isOpen_ball (by rw [h0]; exact mem_ball_self hε), h0] at this
  rw [iteratedDeriv_eq_iteratedFDeriv, hL, this,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext _
  simp [L]

/-- **The Schwarz lemma of order `T`** for a function with vanishing jet. -/
theorem norm_le_of_jet_eq_zero {T : ℕ} {a : (Fin m → ℂ) → ℂ} {R M : ℝ}
    (ha : ∀ z ∈ closedBall (0 : Fin m → ℂ) R, AnalyticAt ℂ a z)
    (hM : ∀ z ∈ closedBall (0 : Fin m → ℂ) R, ‖a z‖ ≤ M) (hj : jet T a = 0)
    {z : Fin m → ℂ} (hz : ‖z‖ < R) : ‖a z‖ ≤ M * (‖z‖ / R) ^ T := by
  have hR : 0 < R := (norm_nonneg z).trans_lt hz
  have h0 : (0 : Fin m → ℂ) ∈ closedBall (0 : Fin m → ℂ) R := mem_closedBall_self hR.le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 h0)
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · rw [pow_zero, mul_one]
    exact hM z (mem_closedBall_zero_iff.2 hz.le)
  -- all the homogeneous parts of the jet vanish
  have hhom : ∀ v : Fin m → ℂ, ∀ j < T, (iteratedFDeriv ℂ j a 0 fun _ ↦ v) = 0 := by
    intro v j hjT
    set p : Polynomial ℂ := ∑ i ∈ Finset.range T,
      Polynomial.monomial i ((i ! : ℂ)⁻¹ * iteratedFDeriv ℂ i a 0 fun _ ↦ v) with hp
    have hp0 : p = 0 := by
      refine Polynomial.funext fun t ↦ ?_
      have h0 : jet T a (t • v) = 0 := congrFun hj (t • v)
      rw [hp, Polynomial.eval_finsetSum, Polynomial.eval_zero, ← h0, jet]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.eval_monomial]
      have e : (iteratedFDeriv ℂ i a 0 fun _ ↦ t • v) =
          t ^ i * iteratedFDeriv ℂ i a 0 fun _ ↦ v := by
        have := (iteratedFDeriv ℂ i a 0).map_smul_univ (fun _ ↦ t) (fun _ ↦ v)
        simpa using this
      rw [e]
      ring
    have hc : p.coeff j = (j ! : ℂ)⁻¹ * iteratedFDeriv ℂ j a 0 fun _ ↦ v := by
      rw [hp, Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hjT)
        fun i _ hij ↦ Polynomial.coeff_monomial_of_ne _ hij.symm,
        Polynomial.coeff_monomial_same]
    rw [hp0, Polynomial.coeff_zero] at hc
    exact (mul_eq_zero.1 hc.symm).resolve_left
      (inv_ne_zero (by exact_mod_cast (Nat.factorial_ne_zero j)))
  rcases eq_or_ne z 0 with rfl | hz0
  · have := hhom 0 0 hT
    rw [iteratedFDeriv_zero_apply] at this
    rw [this, norm_zero]
    positivity
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  set r := R / ‖z‖ with hr
  have hr1 : 1 < r := (one_lt_div hzn).2 hz
  have hmaps : ∀ t ∈ closedBall (0 : ℂ) r, t • z ∈ closedBall (0 : Fin m → ℂ) R := by
    intro t ht
    rw [mem_closedBall_zero_iff] at ht ⊢
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right ht hzn.le).trans_eq (div_mul_cancel₀ _ hzn.ne')
  have hf : AnalyticOnNhd ℂ (fun t : ℂ ↦ a (t • z)) (closedBall 0 r) := fun t ht ↦
    (ha _ (hmaps t ht)).comp_of_eq (analyticAt_id.smul analyticAt_const) rfl
  have h00 : (0 : ℂ) ∈ closedBall (0 : ℂ) r := mem_closedBall_self (by positivity)
  have hord : (T : ℕ∞) ≤ analyticOrderAt (fun t : ℂ ↦ a (t • z)) 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf 0 h00)]
    intro i hi
    rw [iteratedDeriv_line (ha 0 h0), hhom z i hi]
  obtain ⟨g, hg, hfg⟩ := hf.exists_eq_prod_pow_smul {0} (fun _ ↦ T)
    fun x hx ↦ by rw [Finset.mem_singleton.1 hx]; exact hord
  simp only [Finset.prod_singleton, sub_zero, smul_eq_mul] at hfg
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hgb : ‖g 1‖ ≤ M / r ^ T := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) r) isBounded_ball
      (DifferentiableOn.diffContOnCl fun t ht ↦ (hg t
        (closure_ball_subset_closedBall ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_) (subset_closure (mem_ball_zero_iff.2 (by simpa using hr1)))
    rw [frontier_ball _ hr0.ne'] at ht
    have htr : ‖t‖ = r := by simpa using ht
    have htb : t ∈ closedBall (0 : ℂ) r := mem_closedBall_zero_iff.2 htr.le
    have := hM _ (hmaps t htb)
    rw [hfg, norm_mul, norm_pow, htr, mul_comm] at this
    exact (le_div_iff₀ (pow_pos hr0 T)).2 this
  have h1 := hfg 1
  rw [one_smul, one_pow, one_mul] at h1
  rw [h1]
  refine hgb.trans_eq ?_
  rw [hr, div_pow, div_div_eq_mul_div, div_pow, mul_div_assoc]

end FM
