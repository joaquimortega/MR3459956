/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Fock.Uniqueness
public import FeketeManifolds.Abstract.Levels
public import FeketeManifolds.Model.Bergman
import FeketeManifolds.Model.TwoLevels

/-!
# Strict density conditions (Sections 9.2 and 9.4)

If `Λ` is a sampling array, the sets `Λ k` are still sampling at the levels `(1 + ε) k`, and there
is a similar statement for interpolation. The paper proves this in dimension one with the density
theorems of Seip and Wallstén. With the uniqueness theorems of `Fock.Uniqueness` the same argument
works in all dimensions.

## Implementation notes

* Both compactness arguments are by contradiction, along an ultrafilter on the index `j` of the
  counterexamples. The set `Λ (k j)` in the coordinates of the level `k' j` is the dilation of the
  set in the coordinates of the level `k j`; the common lemmas are in `Model.TwoLevels`.
* The dual inequality is used with its kernel `Π(x, b)`: no change of the metric is needed to use
  the universality of the kernel. The sum over the far points is cut off by a continuous function.
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace FM

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure] {S : SectionSystem X} {n : ℕ}
  {β : X → ℝ}
  {P : Set X}

namespace LocalModel

omit [MeasurableSpace X] [BorelSpace X] in
/-- A normalized counterexample to the sup-norm sampling at two levels. -/
private lemma exists_normalized_of_lt {S : SectionSystem X} {k' : ℕ} {Λ : Finset X} {s : X → ℂ}
    (hs : s ∈ S.H k') {m C : ℝ} (hm : 0 ≤ m) (hC : 0 < C) (hΛ : ∀ a ∈ Λ, ‖s a‖ ≤ m) {x : X}
    (hx : C * m < ‖s x‖) :
    ∃ t ∈ S.H k', ∃ z, (∀ y, ‖t y‖ ≤ 1) ∧ ‖t z‖ = 1 ∧ ∀ a ∈ Λ, ‖t a‖ ≤ C⁻¹ := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    ((S.isSectionSpace k').continuous_norm hs).continuousOn
  have hz' : ∀ y, ‖s y‖ ≤ ‖s z‖ := fun y ↦ hz (mem_univ y)
  have h0 : 0 < ‖s z‖ := lt_of_le_of_lt (mul_nonneg hC.le hm) (hx.trans_le (hz' x))
  have hn : ∀ y, ‖(((‖s z‖)⁻¹ : ℝ) : ℂ) * s y‖ = ‖s y‖ / ‖s z‖ := fun y ↦ by
    rw [norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_eq_div]
  refine ⟨(((‖s z‖)⁻¹ : ℝ) : ℂ) • s, Submodule.smul_mem _ _ hs, z, fun y ↦ ?_, ?_,
    fun a ha ↦ ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, hn, div_le_one h0]
    exact hz' y
  · rw [Pi.smul_apply, smul_eq_mul, hn, div_self h0.ne']
  · rw [Pi.smul_apply, smul_eq_mul, hn, div_le_iff₀ h0, inv_mul_eq_div, le_div_iff₀ hC, mul_comm]
    exact (mul_le_mul_of_nonneg_left (hΛ a ha) hC.le).trans (hx.le.trans (hz' x))

omit [V.IsOpenPosMeasure] in
/-- The compactness argument for `exists_sup_sampling`: there is no sequence of normalized
sections at the levels `k' j`, with `k' j / k j → 1`, that tend to zero on `Λ (k j)`. -/
private lemma false_of_sup_sampling_fails (𝓜 : LocalModel S V n univ) (hS : S.IsRegular V n)
    (hM : 𝓜.HasApprox) {Λ : ℕ → Finset X} {δ A B : ℝ} (hδ : 0 < δ) {k k' : ℕ → ℕ}
    (hk : ∀ j, 1 ≤ k j) (hk' : ∀ j, 1 ≤ k' j) (hsep : ∀ j, IsSeparatedAt δ (k j) (Λ (k j)))
    (hsamp : ∀ j, IsSamplingFor V (S.H (k j)) ((k j : ℝ) ^ n) (Λ (k j)) A B)
    (hkT : Tendsto k' atTop atTop) (hratio : Tendsto (fun j ↦ (k' j : ℝ) / k j) atTop (𝓝 1))
    {t : ℕ → X → ℂ} (ht : ∀ j, t j ∈ S.H (k' j)) (h1 : ∀ j y, ‖t j y‖ ≤ 1) {x : ℕ → X}
    (hx : ∀ j, ‖t j (x j)‖ = 1) {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hΛ : ∀ j, ∀ a ∈ Λ (k j), ‖t j a‖ ≤ η j) : False := by
  set l : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hκ' : Tendsto k' l atTop := hkT.mono_left hl
  have hC : 0 < 𝓜.C := zero_lt_one.trans_le 𝓜.one_le_C
  obtain ⟨f, hf, hfb, hlim⟩ := 𝓜.exists_tendsto_loc (l := l) (κ := k') (x := x) hκ'
    (fun _ ↦ mem_univ _) ht h1
  set Γ' : ℕ → Set (Cn n) := fun j ↦ 𝓜.pull (x j) (k j) (Λ (k j))
  have hsepΓ : ∀ j, IsSep (δ / 𝓜.C) (Γ' j) := fun j ↦
    𝓜.isSep_pull (mem_univ _) (hk j) (hsep j)
  obtain ⟨Γ, hΓ, hweak⟩ := exists_tendstoWeakly l (div_pos hδ hC) (.of_forall hsepΓ)
  have hkl : Tendsto k l atTop := by
    have h2 : Tendsto (fun j ↦ (k j : ℝ)) l atTop := by
      have h3 := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hκ'
      refine (h3.atTop_mul_pos one_pos ((hratio.mono_left hl).inv₀ one_ne_zero |>.trans_eq
        (by rw [inv_one]))).congr fun j ↦ ?_
      have : (k' j : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 (hk' j))
      simp only [Function.comp_apply, inv_div]
      field_simp
    exact tendsto_natCast_atTop_iff.1 h2
  have hΓs : IsFockSampling Γ := 𝓜.isFockSampling_of_tendstoWeakly (κ := k) (x := x)
    (Λ := fun j ↦ Λ (k j)) hS hM hkl (fun _ ↦ mem_univ _) hδ hsep hsamp hΓ hweak
  have h0 : ∀ σ ∈ Γ, f σ = 0 := by
    intro σ hσ
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    rw [zero_add]
    obtain ⟨ρ, hρ, hcont⟩ := Metric.continuousAt_iff.1 (hf.continuous.continuousAt (x := σ))
      (ε / 3) (by positivity)
    set M := ‖σ‖ + 1
    have h2 := 𝓜.eventually_exists_mem_pull (l := (l : Filter ℕ)) (κ := k) (κ' := k')
      (x := x) (Λ := fun j ↦ (Λ (k j) : Set X)) (div_pos hδ hC) hk hk'
      (tendsto_sqrt_div_sqrt (hratio.mono_left hl)) hΓ hweak hσ (lt_min hρ one_pos)
    have h3 := Metric.tendstoUniformlyOn_iff.1 (hlim M) (ε / 3) (by positivity)
    have h4 : ∀ᶠ j in (l : Filter ℕ), Real.exp (M ^ 2) * η j < ε / 3 := by
      have := (hη.mono_left hl).const_mul (Real.exp (M ^ 2))
      rw [mul_zero] at this
      exact this.eventually_lt_const (by positivity)
    obtain ⟨j, ⟨w, hw, hwσ⟩, h3j, h4j⟩ := (h2.and (h3.and h4)).exists
    have hwM : ‖w‖ ≤ M := by
      have h5 := norm_le_norm_add_norm_sub' w σ
      rw [← dist_eq_norm] at h5
      linarith [hwσ.trans_le (min_le_right ρ 1)]
    have h5 := h3j w (mem_closedBall_zero_iff.2 hwM)
    have h6 := hcont (hwσ.trans_le (min_le_left _ _))
    have h7 : ‖𝓜.loc (x j) (k' j) (t j) w‖ ≤ Real.exp (M ^ 2) * η j := by
      rw [loc, norm_mul]
      have hwr := mem_ball_zero_iff.1 hw.1
      refine mul_le_mul ((𝓜.norm_fr_le (mem_univ _) (hk' j) hwr).trans ?_) (hΛ j _ hw.2)
        (norm_nonneg _) (Real.exp_nonneg _)
      exact Real.exp_le_exp.2 (pow_le_pow_left₀ (norm_nonneg _) hwM 2)
    rw [dist_eq_norm] at h5 h6
    have e : f σ = (f σ - f w) + (f w - 𝓜.loc (x j) (k' j) (t j) w) +
        𝓜.loc (x j) (k' j) (t j) w := by ring
    rw [e]
    refine (norm_add₃_le).trans ?_
    rw [norm_sub_rev (f σ)]
    linarith
  have hf0 : f = 0 := hΓs.eq_zero (div_pos hδ hC) hΓ hf (C := 1) (N := 0)
    (fun z ↦ by simpa using hfb z) h0
  have h2 : Tendsto (fun j ↦ ‖𝓜.loc (x j) (k' j) (t j) 0‖) l (𝓝 ‖f 0‖) :=
    ((hlim 1).tendsto_at (mem_closedBall_self zero_le_one)).norm
  have h3 : ∀ j, ‖𝓜.loc (x j) (k' j) (t j) 0‖ = 1 := fun j ↦ by
    have hr : ‖(0 : Cn n)‖ < 𝓜.r₀ * √(k' j) := by
      rw [norm_zero]
      exact mul_pos 𝓜.r₀_pos (Real.sqrt_pos.2 (by exact_mod_cast hk' j))
    obtain ⟨ε, h4, -, h5⟩ := 𝓜.norm_loc (mem_univ (x j)) (hk' j) hr (t j)
    have hε : ε = 0 := by simpa using h4
    rw [h5, hε, LocalModel.T, smul_zero, 𝓜.T_zero _ (mem_univ _), hx j]
    simp
  simp_rw [h3] at h2
  have h4 := tendsto_nhds_unique h2 tendsto_const_nhds
  rw [hf0] at h4
  simp at h4

omit [V.IsOpenPosMeasure] in
/-- A sampling array is sampling for the supremum norm at the levels in `[k, (1 + ε) k]`. -/
theorem exists_sup_sampling (𝓜 : LocalModel S V n univ) (hS : S.IsRegular V n) (hM : 𝓜.HasApprox)
    {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ) (h : S.IsSamplingArray V n Λ) :
    ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ k' : ℕ, k ≤ k' →
      (k' : ℝ) ≤ (1 + ε) * k → ∀ s ∈ S.H k', ∀ m : ℝ, 0 ≤ m → (∀ a ∈ Λ k, ‖s a‖ ≤ m) →
        ∀ x, ‖s x‖ ≤ C * m := by
  obtain ⟨δ, hδ, hsep⟩ := hΛ
  obtain ⟨kA, A, B, -, -, hsamp⟩ := h
  by_contra hcon
  push Not at hcon
  have hex : ∀ j : ℕ, ∃ k k' : ℕ, j + 1 ≤ k ∧ kA ≤ k ∧ k ≤ k' ∧
      (k' : ℝ) ≤ (1 + 1 / ((j : ℝ) + 1)) * k ∧ ∃ t ∈ S.H k', ∃ x, (∀ y, ‖t y‖ ≤ 1) ∧
        ‖t x‖ = 1 ∧ ∀ a ∈ Λ k, ‖t a‖ ≤ ((j : ℝ) + 1)⁻¹ := by
    intro j
    obtain ⟨k, hk, k', hkk, hk'k, s, hs, m, hm, hsm, x, hx⟩ :=
      hcon (1 / ((j : ℝ) + 1)) ((j : ℝ) + 1) (by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) j]) (max (j + 1) kA)
        (le_trans (by omega) (le_max_left _ _))
    exact ⟨k, k', (le_max_left _ _).trans hk, (le_max_right _ _).trans hk, hkk, hk'k,
      exists_normalized_of_lt hs hm (by positivity) hsm hx⟩
  choose k k' hjk hkA hkk hk'k t ht x h1 hx hsmall using hex
  have hk1 : ∀ j, 1 ≤ k j := fun j ↦ le_trans (by omega) (hjk j)
  have hk0 : ∀ j, (0 : ℝ) < k j := fun j ↦ by exact_mod_cast hk1 j
  have hη : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine false_of_sup_sampling_fails 𝓜 hS hM hδ hk1 (fun j ↦ (hk1 j).trans (hkk j))
    (fun j ↦ hsep _ (hk1 j)) (fun j ↦ hsamp _ (hkA j))
    (tendsto_atTop_mono (fun j ↦ (Nat.le_succ j).trans ((hjk j).trans (hkk j))) tendsto_id)
    ?_ ht h1 hx hη hsmall
  have h2 : Tendsto (fun j : ℕ ↦ 1 + ((j : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
    simpa using hη.const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun j ↦ ?_)
    fun j ↦ ?_
  · rw [one_le_div (hk0 j)]
    exact_mod_cast hkk j
  · rw [div_le_iff₀ (hk0 j), ← one_div]
    exact hk'k j

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- A normalized counterexample to the dual inequality at two levels. -/
private lemma exists_normalized_of_dual {Λ : Finset X} {g : X → X → ℂ} {a : X → ℂ} {m C K : ℝ}
    (hm : 0 ≤ m) (hC : 0 < C) (hK : 0 ≤ K) (hg : ∀ x, ‖∑ b ∈ Λ, a b * g x b‖ ≤ m * K)
    {b : X} (hb : b ∈ Λ) (hab : C * m < ‖a b‖) :
    ∃ a' : X → ℂ, ∃ z ∈ Λ, (∀ y ∈ Λ, ‖a' y‖ ≤ 1) ∧ ‖a' z‖ = 1 ∧
      ∀ x, ‖∑ y ∈ Λ, a' y * g x y‖ ≤ C⁻¹ * K := by
  obtain ⟨z, hz, hmax⟩ := Λ.exists_max_image (fun y ↦ ‖a y‖) ⟨b, hb⟩
  have h0 : 0 < ‖a z‖ := lt_of_le_of_lt (mul_nonneg hC.le hm) (hab.trans_le (hmax b hb))
  have hn : ∀ w : ℂ, ‖(((‖a z‖)⁻¹ : ℝ) : ℂ) * w‖ = ‖w‖ / ‖a z‖ := fun w ↦ by
    rw [norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_eq_div]
  refine ⟨fun y ↦ (((‖a z‖)⁻¹ : ℝ) : ℂ) * a y, z, hz, fun y hy ↦ ?_, ?_, fun x ↦ ?_⟩
  · rw [hn, div_le_one h0]
    exact hmax y hy
  · rw [hn, div_self h0.ne']
  · simp_rw [mul_assoc]
    rw [← Finset.mul_sum, hn, div_le_iff₀ h0, inv_mul_eq_div, div_mul_eq_mul_div,
      le_div_iff₀ hC]
    refine (mul_le_mul_of_nonneg_right (hg x) hC.le).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (hab.le.trans (hmax b hb)) hK
    linarith

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- The terms of the far points in the dual sum are small. -/
private lemma norm_sum_sub_sum_le (𝓜 : LocalModel S V n univ) {x : X} {k : ℕ} (hk : 1 ≤ k)
    {Λ : Finset X} {a F : X → ℂ} (ha : ∀ b ∈ Λ, ‖a b‖ ≤ 1) {P : Finset (Cn n)}
    (hP : ∀ w, w ∈ P → w ∈ 𝓜.pull x k Λ) {χ : Cn n → ℝ} (hχ : ∀ w, 0 ≤ χ w ∧ χ w ≤ 1) {R : ℝ}
    (hχ1 : ∀ w, ‖w‖ ≤ R → χ w = 1)
    (hPR : ∀ w ∈ 𝓜.pull x k Λ, ‖w‖ ≤ R → w ∈ P) {E : X → ℝ} (hE : ∀ b, 0 ≤ E b)
    (hfar : ∀ b ∈ Λ, (∀ w : Cn n, ‖w‖ ≤ R → ‖w‖ < 𝓜.r₀ * √k → 𝓜.T x k w ≠ b) → ‖F b‖ ≤ E b) :
    ‖∑ b ∈ Λ, a b * F b - ∑ w ∈ P, (χ w : ℂ) * (a (𝓜.T x k w) * F (𝓜.T x k w))‖ ≤
      ∑ b ∈ Λ, E b := by
  classical
  have hsk : (0 : ℝ) < √k := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hmaps : ∀ w ∈ P, 𝓜.T x k w ∈ Λ := fun w hw ↦ (hP w hw).2
  have hinj : Set.InjOn (𝓜.T x k) P := by
    intro w hw w' hw' he
    have hmem : ∀ u ∈ P, (√(k : ℝ))⁻¹ • u ∈ ball (0 : Cn n) 𝓜.r₀ := fun u hu ↦ by
      have h1 := mem_ball_zero_iff.1 (hP u hu).1
      rwa [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hsk.le, inv_mul_eq_div,
        div_lt_iff₀ hsk]
    have h1 := 𝓜.le_dist x (mem_univ _) _ (hmem w hw) _ (hmem w' hw')
    rw [show 𝓜.T₀ x ((√(k : ℝ))⁻¹ • w) = 𝓜.T₀ x ((√(k : ℝ))⁻¹ • w') from he, dist_self,
      mul_zero] at h1
    exact smul_right_injective (Cn n) (inv_ne_zero hsk.ne') (dist_le_zero.1 h1)
  set θ : X → ℝ := fun b ↦ ∑ w ∈ P with 𝓜.T x k w = b, χ w with hθ
  have hfib : ∑ w ∈ P, (χ w : ℂ) * (a (𝓜.T x k w) * F (𝓜.T x k w)) =
      ∑ b ∈ Λ, (θ b : ℂ) * (a b * F b) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hθ, Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.1 hw).2]
  have hcard : ∀ b, (P.filter fun w ↦ 𝓜.T x k w = b).card ≤ 1 := fun b ↦
    Finset.card_le_one.2 fun w hw w' hw' ↦ by
      rw [Finset.mem_filter] at hw hw'
      exact hinj hw.1 hw'.1 (hw.2.trans hw'.2.symm)
  have hθ01 : ∀ b, 0 ≤ θ b ∧ θ b ≤ 1 := fun b ↦ by
    refine ⟨Finset.sum_nonneg fun w _ ↦ (hχ w).1, ?_⟩
    refine (Finset.sum_le_card_nsmul _ _ 1 fun w _ ↦ (hχ w).2).trans ?_
    simpa using (Nat.cast_le (α := ℝ)).2 (hcard b)
  rw [hfib, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb ↦ ?_)
  have e : a b * F b - (θ b : ℂ) * (a b * F b) = ((1 - θ b : ℝ) : ℂ) * (a b * F b) := by
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hθ01 b).2]), norm_mul]
  by_cases h : ∀ w : Cn n, ‖w‖ ≤ R → ‖w‖ < 𝓜.r₀ * √k → 𝓜.T x k w ≠ b
  · refine (mul_le_of_le_one_left (by positivity) (by linarith [(hθ01 b).1])).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha b hb)).trans (hfar b hb h)
  · push Not at h
    obtain ⟨w, hwR, hwr, hwb⟩ := h
    have hwP : w ∈ P := hPR w ⟨mem_ball_zero_iff.2 hwr, hwb ▸ hb⟩ hwR
    have h1 : χ w ≤ θ b := Finset.single_le_sum (f := χ) (fun u _ ↦ (hχ u).1)
      (Finset.mem_filter.2 ⟨hwP, hwb⟩)
    rw [hχ1 w hwR] at h1
    rw [le_antisymm (hθ01 b).2 h1, sub_self, zero_mul]
    exact hE b

/-- The term of the point `u` in the dual sum at the point `z`, in the scaled coordinates, with a
cut-off `χ`. -/
private noncomputable def cutoffTerm (𝓜 : LocalModel S V n univ) (x : X) (k : ℕ) (a : X → ℂ)
    (z : Cn n) (χ : Cn n → ℝ) (u : Cn n) : ℂ :=
  𝓜.fr x k z * ((Real.pi ^ n * 𝓜.D x / (k : ℝ) ^ n : ℝ) : ℂ) *
    ((χ u : ℂ) * (a (𝓜.T x k u) * kernel V (S.H k) (𝓜.T x k z) (𝓜.T x k u)))

/-- The limit of one term of the dual sum, from the universality of the kernel. -/
private lemma tendsto_cutoffTerm (𝓜 : LocalModel S V n univ) (hM : 𝓜.HasPeak) {l : Filter ℕ}
    {k' : ℕ → ℕ} (hk'1 : ∀ j, 1 ≤ k' j) (hk'T : Tendsto k' l atTop) {x : ℕ → X}
    {a : ℕ → X → ℂ} {w : ℕ → Cn n} {σ z : Cn n} (hwσ : Tendsto w l (𝓝 σ))
    (hwm : ∀ᶠ j in l, ‖w j‖ < 𝓜.r₀ * √(k' j)) {α : ℂ}
    (hα : Tendsto (fun j ↦ a j (𝓜.T (x j) (k' j) (w j)) *
      ((‖𝓜.fr (x j) (k' j) (w j)‖ : ℂ) / conj (𝓜.fr (x j) (k' j) (w j)))) l (𝓝 α))
    {χ : Cn n → ℝ} (hχ : Continuous χ) :
    Tendsto (fun j ↦ cutoffTerm 𝓜 (x j) (k' j) (a j) z χ (w j)) l
      (𝓝 ((χ σ : ℂ) * (α * Complex.exp (inner ℂ σ z) * Real.exp (-‖σ‖ ^ 2 / 2)))) := by
  set U : ℕ → ℂ := fun j ↦ ((Real.pi ^ n * 𝓜.D (x j) / (k' j : ℝ) ^ n : ℝ) : ℂ) *
    (𝓜.fr (x j) (k' j) z *
      kernel V (S.H (k' j)) (𝓜.T (x j) (k' j) z) (𝓜.T (x j) (k' j) (w j)) *
        conj (𝓜.fr (x j) (k' j) (w j))) with hU
  have hUt : Tendsto U l (𝓝 (Complex.exp (inner ℂ σ z))) := by
    have h1 : Tendsto (fun j ↦ U j - Complex.exp (inner ℂ (w j) z)) l (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
      obtain ⟨k₀, -, hu⟩ := 𝓜.kernel_universality hM (max ‖z‖ (‖σ‖ + 1)) (half_pos hε)
      filter_upwards [hk'T.eventually_ge_atTop k₀,
        hwσ.norm.eventually_le_const (lt_add_one ‖σ‖)] with j h2 h3
      rw [dist_zero_right]
      exact (hu _ h2 (x j) z (w j) (le_max_left _ _)
        (h3.trans (le_max_right _ _))).trans_lt (half_lt_self hε)
    have h2 := h1.add ((hwσ.inner (𝕜 := ℂ) (tendsto_const_nhds (x := z))).cexp)
    rw [zero_add] at h2
    exact h2.congr fun j ↦ sub_add_cancel _ _
  have hfr := 𝓜.tendsto_norm_fr (fun j ↦ mem_univ (x j)) hk'T hwσ
  have hχt : Tendsto (fun j ↦ (χ (w j) : ℂ)) l (𝓝 (χ σ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((hχ.tendsto _).comp hwσ)
  have hinv := (Complex.continuous_ofReal.tendsto _).comp (hfr.inv₀ (Real.exp_pos _).ne')
  have h3 := hχt.mul ((hα.mul hUt).mul hinv)
  have e : (χ σ : ℂ) * (α * Complex.exp (inner ℂ σ z) *
      (((Real.exp (‖σ‖ ^ 2 / 2))⁻¹ : ℝ) : ℂ)) =
      (χ σ : ℂ) * (α * Complex.exp (inner ℂ σ z) * Real.exp (-‖σ‖ ^ 2 / 2)) := by
    rw [← Real.exp_neg, neg_div]
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [hwm] with j hj
  obtain ⟨ε, -, -, h4⟩ := 𝓜.exists_norm_fr (mem_univ (x j)) (hk'1 j) hj
  have h5 : ‖𝓜.fr (x j) (k' j) (w j)‖ ≠ 0 := h4 ▸ (Real.exp_pos _).ne'
  have h6 : conj (𝓜.fr (x j) (k' j) (w j)) ≠ 0 := by
    rwa [Ne, map_eq_zero, ← norm_eq_zero]
  have h7 : ((‖𝓜.fr (x j) (k' j) (w j)‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h5
  simp only [Function.comp_apply, hU, cutoffTerm, Complex.ofReal_inv]
  field_simp

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- At one level, the sum of the terms of the points near the origin is small: the full sum is
small by the hypothesis, and the far points contribute little. -/
private lemma norm_sum_cutoffTerm_le (𝓜 : LocalModel S V n univ) {x : X} {k : ℕ} (hk : 1 ≤ k)
    {Λ : Finset X} {δ : ℝ} (hδ : 0 < δ) (hsep : IsSeparatedAt δ k Λ) {a : X → ℂ}
    (ha : ∀ b ∈ Λ, ‖a b‖ ≤ 1) {η cd Cd Ms R : ℝ} (hcd : 0 < cd) (hCd : 0 < Cd) {z : Cn n}
    (hz : ‖z‖ < 𝓜.r₀ * √k)
    (hsmall : ∀ y, ‖∑ b ∈ Λ, a b * kernel V (S.H k) y b‖ ≤ η * (k : ℝ) ^ n)
    (hdec : ∀ y y', ‖kernel V (S.H k) y y'‖ ≤
      Cd * (k : ℝ) ^ n * Real.exp (-cd * √k * dist y y'))
    (hsum : ∀ y, ∑ b ∈ Λ, Real.exp (-(cd / 2) * √k * dist y b) ≤ Ms)
    (hfar : ∀ b : X, (∃ u : Cn n, ‖u‖ ≤ R ∧ ‖u‖ < 𝓜.r₀ * √k ∧ 𝓜.T x k u = b) ∨
      (R - ‖z‖) / 𝓜.C ≤ √k * dist (𝓜.T x k z) b)
    {F : Finset (Cn n)} {w : Cn n → Cn n} (hmem : ∀ σ ∈ F, w σ ∈ 𝓜.pull x k Λ)
    (hinj : Set.InjOn w F)
    (hcov : ∀ u ∈ 𝓜.pull x k Λ, ‖u‖ ≤ R + 1 → ∃ σ ∈ F, w σ = u) {χ : Cn n → ℝ}
    (hχ : ∀ u, 0 ≤ χ u ∧ χ u ≤ 1) (hχ1 : ∀ u, ‖u‖ ≤ R → χ u = 1)
    (hχ0 : ∀ u, R + 1 < ‖u‖ → χ u = 0) :
    ‖∑ σ ∈ F, cutoffTerm 𝓜 x k a z χ (w σ)‖ ≤
      Real.exp (‖z‖ ^ 2) * (Real.pi ^ n * 𝓜.C) * η +
        Real.exp (‖z‖ ^ 2) * (Real.pi ^ n * 𝓜.C) * Cd * Ms *
          Real.exp (cd / (2 * 𝓜.C) * ‖z‖) * Real.exp (-(cd / (2 * 𝓜.C)) * R) := by
  classical
  have hC : 0 < 𝓜.C := zero_lt_one.trans_le 𝓜.one_le_C
  set B := Real.exp (‖z‖ ^ 2) * (Real.pi ^ n * 𝓜.C) with hB
  have hkn : (0 : ℝ) < (k : ℝ) ^ n := pow_pos (by exact_mod_cast hk) n
  have hfin : (𝓜.pull x k Λ ∩ closedBall 0 (R + 1)).Finite :=
    (𝓜.isSep_pull (mem_univ _) hk hsep).finite_inter_closedBall (by positivity) _
  set Φ : ℂ := 𝓜.fr x k z * ((Real.pi ^ n * 𝓜.D x / (k : ℝ) ^ n : ℝ) : ℂ) with hΦ
  set Pj := hfin.toFinset with hPj
  have hmemP : ∀ u, u ∈ Pj ↔ u ∈ 𝓜.pull x k Λ ∧ ‖u‖ ≤ R + 1 := fun u ↦ by
    rw [hPj, Set.Finite.mem_toFinset, mem_inter_iff, mem_closedBall_zero_iff]
  have hsub : Pj ⊆ F.image w := fun u hu ↦ by
    obtain ⟨hu1, hu2⟩ := (hmemP u).1 hu
    obtain ⟨σ, hσ, he⟩ := hcov u hu1 hu2
    exact Finset.mem_image.2 ⟨σ, hσ, he⟩
  have hsumF : ∑ σ ∈ F, cutoffTerm 𝓜 x k a z χ (w σ) =
      Φ * ∑ u ∈ Pj, (χ u : ℂ) *
        (a (𝓜.T x k u) * kernel V (S.H k) (𝓜.T x k z) (𝓜.T x k u)) := by
    rw [Finset.mul_sum, ← Finset.sum_image (f := cutoffTerm 𝓜 x k a z χ) hinj]
    refine (Finset.sum_subset hsub fun u hu hu' ↦ ?_).symm
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hu
    have h1 : R + 1 < ‖w σ‖ := by
      by_contra h2
      exact hu' ((hmemP _).2 ⟨hmem σ hσ, not_lt.1 h2⟩)
    simp only [cutoffTerm, hχ0 _ h1, Complex.ofReal_zero, zero_mul, mul_zero]
  have hΦn : ‖Φ‖ * (k : ℝ) ^ n ≤ B := by
    have hD := 𝓜.J_mem x (mem_univ _) 0 (mem_ball_self 𝓜.r₀_pos)
    have hD0 : 0 ≤ 𝓜.D x := (inv_nonneg.2 hC.le).trans hD.1
    have h1 := 𝓜.norm_fr_le (mem_univ x) hk hz
    have h2 : ‖Φ‖ * (k : ℝ) ^ n = ‖𝓜.fr x k z‖ * (Real.pi ^ n * 𝓜.D x) := by
      rw [hΦ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      field_simp
    rw [h2, hB]
    exact mul_le_mul h1 (mul_le_mul_of_nonneg_left hD.2.1 (by positivity)) (by positivity)
      (Real.exp_nonneg _)
  set E : X → ℝ := fun b ↦ Cd * (k : ℝ) ^ n * Real.exp (-(cd / (2 * 𝓜.C)) * (R - ‖z‖)) *
    Real.exp (-(cd / 2) * √k * dist (𝓜.T x k z) b) with hE
  have hrem := norm_sum_sub_sum_le 𝓜 (x := x) hk (Λ := Λ) (a := a)
    (F := fun b ↦ kernel V (S.H k) (𝓜.T x k z) b) ha (P := Pj)
    (fun u hu ↦ ((hmemP u).1 hu).1) hχ (R := R) hχ1
    (fun u hu huR ↦ (hmemP u).2 ⟨hu, by linarith⟩) (E := E) (fun b ↦ by positivity)
    (fun b _ hb ↦ by
      rcases hfar b with ⟨u, hu1, hu2, hu3⟩ | hd
      · exact absurd hu3 (hb u hu1 hu2)
      refine (hdec _ _).trans ?_
      simp only [hE]
      rw [mul_assoc (Cd * (k : ℝ) ^ n), ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have h1 := mul_le_mul_of_nonneg_left hd (half_pos hcd).le
      have e : cd / 2 * ((R - ‖z‖) / 𝓜.C) = cd / (2 * 𝓜.C) * (R - ‖z‖) := by field_simp
      rw [e] at h1
      linarith)
  have hEsum : ∑ b ∈ Λ, E b ≤
      Cd * (k : ℝ) ^ n * Real.exp (-(cd / (2 * 𝓜.C)) * (R - ‖z‖)) * Ms := by
    rw [hE, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum _) (by positivity)
  have h1 := hsmall (𝓜.T x k z)
  have h2 := (norm_le_norm_add_norm_sub _ _).trans (add_le_add h1 (hrem.trans hEsum))
  rw [hsumF, norm_mul]
  refine (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans ?_
  have hη0 : 0 ≤ η := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) hkn
  have hMs0 : 0 ≤ Ms := (Finset.sum_nonneg fun b _ ↦ (Real.exp_pos _).le).trans (hsum x)
  have hexp : Real.exp (-(cd / (2 * 𝓜.C)) * (R - ‖z‖)) =
      Real.exp (cd / (2 * 𝓜.C) * ‖z‖) * Real.exp (-(cd / (2 * 𝓜.C)) * R) := by
    rw [← Real.exp_add]
    ring_nf
  refine le_of_eq_of_le (b := (‖Φ‖ * (k : ℝ) ^ n) *
    (η + Cd * Real.exp (-(cd / (2 * 𝓜.C)) * (R - ‖z‖)) * Ms)) (by ring) ?_
  refine (mul_le_mul_of_nonneg_right hΦn (by positivity)).trans_eq ?_
  rw [hexp]
  ring

/-- The limit identity of the dual argument, up to the terms of the far points. Here `w σ j` are
the points of the sets that follow the points `σ` of the weak limit, and `α σ` are the limits of
the coefficients, with the phases of the frame. -/
private lemma norm_sum_cutoff_le (𝓜 : LocalModel S V n univ) (hV : VolumeBounds V (2 * n))
    (hM : 𝓜.HasPeak) (hP : S.IsPositive V n β) {Λ : ℕ → Finset X} {δ : ℝ} (hδ : 0 < δ)
    {k k' : ℕ → ℕ} {l : Filter ℕ} [l.NeBot] (hk'1 : ∀ j, 1 ≤ k' j)
    (hsep' : ∀ j, IsSeparatedAt (δ / 2) (k' j) (Λ (k j))) (hk'T : Tendsto k' l atTop)
    {x : ℕ → X} {a : ℕ → X → ℂ} (ha1 : ∀ j, ∀ b ∈ Λ (k j), ‖a j b‖ ≤ 1) {η : ℕ → ℝ}
    (hη : Tendsto η l (𝓝 0))
    (hsmall : ∀ j y, ‖∑ b ∈ Λ (k j), a j b * kernel V (S.H (k' j)) y b‖ ≤ η j * (k' j : ℝ) ^ n)
    {Γ : Set (Cn n)} {w : Cn n → ℕ → Cn n}
    (hw : ∀ σ ∈ Γ, Tendsto (w σ) l (𝓝 σ) ∧
      ∀ᶠ j in l, w σ j ∈ 𝓜.pull (x j) (k' j) (Λ (k j)))
    (hwR : ∀ R : ℝ, ∀ᶠ j in l, ∀ b ∈ 𝓜.pull (x j) (k' j) (Λ (k j)), ‖b‖ ≤ R →
      ∃ σ ∈ Γ, ‖σ‖ ≤ R + 2 ∧ b = w σ j)
    {α : Cn n → ℂ}
    (hα : ∀ σ ∈ Γ, Tendsto (fun j ↦ a j (𝓜.T (x j) (k' j) (w σ j)) *
      ((‖𝓜.fr (x j) (k' j) (w σ j)‖ : ℂ) / conj (𝓜.fr (x j) (k' j) (w σ j)))) l (𝓝 (α σ)))
    (z : Cn n) :
    ∃ K c : ℝ, 0 < c ∧ ∀ R : ℝ, ∀ F : Finset (Cn n),
      (∀ σ, σ ∈ F ↔ σ ∈ Γ ∧ ‖σ‖ ≤ R + 3) → ∀ χ : Cn n → ℝ, Continuous χ →
      (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) → (∀ u, ‖u‖ ≤ R → χ u = 1) → (∀ u, R + 1 < ‖u‖ → χ u = 0) →
      ‖∑ σ ∈ F, (χ σ : ℂ) * (α σ * Complex.exp (inner ℂ σ z) * Real.exp (-‖σ‖ ^ 2 / 2))‖ ≤
        K * Real.exp (-c * R) := by
  classical
  have hC : 0 < 𝓜.C := zero_lt_one.trans_le 𝓜.one_le_C
  obtain ⟨cd, Cd, hcd, hCd, kd, -, hdec⟩ := hP.decay
  obtain ⟨Ms, -, ks, -, hsum⟩ := exists_sum_exp_dist_le hV (half_pos hcd) (half_pos hδ)
  set B := Real.exp (‖z‖ ^ 2) * (Real.pi ^ n * 𝓜.C)
  refine ⟨B * Cd * Ms * Real.exp (cd / (2 * 𝓜.C) * ‖z‖), cd / (2 * 𝓜.C), by positivity,
    fun R F hF χ hχc hχ hχ1 hχ0 ↦ ?_⟩
  have hlim : Tendsto (fun j ↦ ∑ σ ∈ F, cutoffTerm 𝓜 (x j) (k' j) (a j) z χ (w σ j)) l
      (𝓝 (∑ σ ∈ F, (χ σ : ℂ) *
        (α σ * Complex.exp (inner ℂ σ z) * Real.exp (-‖σ‖ ^ 2 / 2)))) := by
    refine tendsto_finsetSum _ fun σ hσ ↦ ?_
    have hσΓ := ((hF σ).1 hσ).1
    exact tendsto_cutoffTerm 𝓜 hM hk'1 hk'T (hw σ hσΓ).1
      ((hw σ hσΓ).2.mono fun j hj ↦ mem_ball_zero_iff.1 hj.1) (hα σ hσΓ) hχc
  have hbound : ∀ᶠ j in l, ‖∑ σ ∈ F, cutoffTerm 𝓜 (x j) (k' j) (a j) z χ (w σ j)‖ ≤
      B * η j + B * Cd * Ms * Real.exp (cd / (2 * 𝓜.C) * ‖z‖) *
        Real.exp (-(cd / (2 * 𝓜.C)) * R) := by
    obtain ⟨kf, -, hfar⟩ := 𝓜.exists_mem_image_or_le_dist (fun _ ↦ mem_univ _)
      (M := ‖z‖) (R := R)
    have hsk : Tendsto (fun j ↦ √(k' j : ℝ)) l atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hk'T)
    have hF' : ∀ᶠ j in l, ∀ σ ∈ F, w σ j ∈ 𝓜.pull (x j) (k' j) (Λ (k j)) := by
      exact (Finset.eventually_all F).2 fun σ hσ ↦ (hw σ ((hF σ).1 hσ).1).2
    have hFsep : ∀ᶠ j in l, ∀ σ ∈ F, ∀ τ ∈ F, w σ j = w τ j → σ = τ := by
      refine (Finset.eventually_all F).2 fun σ hσ ↦ (Finset.eventually_all F).2 fun τ hτ ↦ ?_
      by_cases h : σ = τ
      · exact .of_forall fun _ _ ↦ h
      have h1 := (hw σ ((hF σ).1 hσ).1).1.dist (hw τ ((hF τ).1 hτ).1).1
      filter_upwards [h1.eventually_const_lt (dist_pos.2 h)] with j hj he
      rw [he, dist_self] at hj
      exact (lt_irrefl _ hj).elim
    filter_upwards [hk'T.eventually_ge_atTop (max kd (max ks kf)),
      (hsk.const_mul_atTop 𝓜.r₀_pos).eventually_gt_atTop ‖z‖, hF', hFsep, hwR (R + 1)]
      with j hj hzj hFj hFinj hRj
    have hjd : kd ≤ k' j := (le_max_left _ _).trans hj
    have hjs : ks ≤ k' j := ((le_max_left _ _).trans (le_max_right _ _)).trans hj
    have hjf : kf ≤ k' j := ((le_max_right _ _).trans (le_max_right _ _)).trans hj
    exact norm_sum_cutoffTerm_le 𝓜 (hk'1 j) (half_pos hδ) (hsep' j) (ha1 j) hcd hCd hzj
      (hsmall j) (hdec _ hjd) (hsum _ hjs _ (hsep' j)) (hfar _ hjf _ z le_rfl hzj) hFj
      (fun σ hσ τ hτ he ↦ hFinj σ hσ τ hτ he)
      (fun u hu huR ↦ by
        obtain ⟨σ, hσ, hσn, he⟩ := hRj u hu huR
        exact ⟨σ, (hF σ).2 ⟨hσ, by linarith⟩, he.symm⟩) hχ hχ1 hχ0
  have h1 := (hη.const_mul B).add_const (B * Cd * Ms * Real.exp (cd / (2 * 𝓜.C) * ‖z‖) *
    Real.exp (-(cd / (2 * 𝓜.C)) * R))
  rw [mul_zero, zero_add] at h1
  exact le_of_tendsto_of_tendsto hlim.norm h1 hbound

/-- The limit identity: the normalized kernels at the points of the weak limit are dependent. -/
private lemma tsum_eq_zero_of_cutoff {Γ : Set (Cn n)} {δ : ℝ} (hδ : 0 < δ) (hΓ : IsSep δ Γ)
    {α : Cn n → ℂ} (hα : ∀ σ ∈ Γ, ‖α σ‖ ≤ 1) (z : Cn n) {K c : ℝ} (hc : 0 < c)
    (h : ∀ R : ℝ, ∀ F : Finset (Cn n), (∀ σ, σ ∈ F ↔ σ ∈ Γ ∧ ‖σ‖ ≤ R + 3) →
      ∀ χ : Cn n → ℝ, Continuous χ → (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) → (∀ u, ‖u‖ ≤ R → χ u = 1) →
      (∀ u, R + 1 < ‖u‖ → χ u = 0) →
      ‖∑ σ ∈ F, (χ σ : ℂ) * (α σ * Complex.exp (inner ℂ σ z) * Real.exp (-‖σ‖ ^ 2 / 2))‖ ≤
        K * Real.exp (-c * R)) :
    ∑' σ : Γ, α σ * Complex.exp (inner ℂ (σ : Cn n) z) * Real.exp (-‖(σ : Cn n)‖ ^ 2 / 2) =
      0 := by
  classical
  set e : Cn n → ℂ := fun σ ↦ α σ * Complex.exp (inner ℂ σ z) * Real.exp (-‖σ‖ ^ 2 / 2) with he
  set χ : ℕ → Cn n → ℝ := fun m u ↦ max 0 (min 1 (m + 1 - ‖u‖)) with hχ
  have hχ01 : ∀ m u, 0 ≤ χ m u ∧ χ m u ≤ 1 := fun m u ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ1 : ∀ (m : ℕ) u, ‖u‖ ≤ m → χ m u = 1 := fun m u hu ↦ by
    simp only [hχ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hχ0 : ∀ (m : ℕ) u, (m : ℝ) + 1 < ‖u‖ → χ m u = 0 := fun m u hu ↦
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hbd : ∀ σ : Γ, ‖e σ‖ ≤ Real.exp (‖z‖ ^ 2) * Real.exp (-‖(σ : Cn n)‖ ^ 2 / 4) := by
    intro σ
    have h1 : (inner ℂ (σ : Cn n) z).re ≤ ‖(σ : Cn n)‖ * ‖z‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    rw [he]
    simp only [norm_mul, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (Real.exp_nonneg _)
      (hα _ σ.property)) (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [sq_nonneg (‖(σ : Cn n)‖ / 2 - ‖z‖)]
  have hsum := (hΓ.summable_exp_neg_sq hδ).mul_left (Real.exp (‖z‖ ^ 2))
  have hfin : ∀ m : ℕ, (Γ ∩ closedBall 0 ((m : ℝ) + 3)).Finite := fun m ↦
    hΓ.finite_inter_closedBall hδ _
  have hlim : Tendsto (fun m ↦ ∑' σ : Γ, (χ m σ : ℂ) * e σ) atTop (𝓝 (∑' σ : Γ, e σ)) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun σ ↦ ?_) (.of_forall fun m σ ↦ ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈‖(σ : Cn n)‖⌉₊] with m hm
      rw [hχ1 m _ ((Nat.le_ceil _).trans (by exact_mod_cast hm)), Complex.ofReal_one, one_mul]
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ01 m σ).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ01 m σ).2).trans (hbd σ)
  have hle : ∀ m : ℕ, ‖∑' σ : Γ, (χ m σ : ℂ) * e σ‖ ≤ K * Real.exp (-c * m) := by
    intro m
    set F := (hfin m).toFinset with hF
    have hmem : ∀ σ, σ ∈ F ↔ σ ∈ Γ ∧ ‖σ‖ ≤ (m : ℝ) + 3 := fun σ ↦ by
      rw [hF, Set.Finite.mem_toFinset, mem_inter_iff, mem_closedBall_zero_iff]
    have h1 : ∑' σ : Γ, (χ m σ : ℂ) * e σ = ∑ σ ∈ F, (χ m σ : ℂ) * e σ := by
      rw [tsum_subtype Γ fun σ ↦ (χ m σ : ℂ) * e σ, tsum_eq_sum (s := F) fun σ hσ ↦ ?_]
      · exact Finset.sum_congr rfl fun σ hσ ↦ indicator_of_mem ((hmem σ).1 hσ).1 _
      by_cases h2 : σ ∈ Γ
      · have h3 : (m : ℝ) + 1 < ‖σ‖ := by
          have : ¬‖σ‖ ≤ (m : ℝ) + 3 := fun h3 ↦ hσ ((hmem σ).2 ⟨h2, h3⟩)
          linarith
        rw [indicator_of_mem h2, hχ0 m σ h3, Complex.ofReal_zero, zero_mul]
      · exact indicator_of_notMem h2 _
    rw [h1]
    exact h m F hmem (χ m) (by fun_prop) (hχ01 m) (hχ1 m) (hχ0 m)
  have h0 : Tendsto (fun m : ℕ ↦ K * Real.exp (-c * m)) atTop (𝓝 0) := by
    have : Tendsto (fun m : ℕ ↦ Real.exp (-c * m)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
        (neg_lt_zero.2 hc))
    simpa using this.const_mul K
  exact tendsto_nhds_unique hlim (squeeze_zero_norm hle h0)

/-- The compactness argument for `exists_dual_bound`. -/
private lemma false_of_dual_bound_fails (𝓜 : LocalModel S V n univ) (hV : VolumeBounds V (2 * n))
    (hM : 𝓜.HasPeak) (hP : S.IsPositive V n β) {Λ : ℕ → Finset X} {δ C₀ : ℝ} (hδ : 0 < δ)
    {k k' : ℕ → ℕ} (hk : ∀ j, 1 ≤ k j) (hk' : ∀ j, 1 ≤ k' j)
    (hsep : ∀ j, IsSeparatedAt δ (k j) (Λ (k j)))
    (hsep' : ∀ j, IsSeparatedAt (δ / 2) (k' j) (Λ (k j)))
    (hint : ∀ j, IsInterpolationFor V (S.H (k j)) ((k j : ℝ) ^ n) (Λ (k j)) C₀)
    (hkT : Tendsto k atTop atTop) (hk'T : Tendsto k' atTop atTop)
    (hratio : Tendsto (fun j ↦ (k' j : ℝ) / k j) atTop (𝓝 1)) {x : ℕ → X}
    (hxΛ : ∀ j, x j ∈ Λ (k j)) {a : ℕ → X → ℂ} (ha1 : ∀ j, ∀ b ∈ Λ (k j), ‖a j b‖ ≤ 1)
    (hax : ∀ j, ‖a j (x j)‖ = 1) {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hsmall : ∀ j y,
      ‖∑ b ∈ Λ (k j), a j b * kernel V (S.H (k' j)) y b‖ ≤ η j * (k' j : ℝ) ^ n) : False := by
  classical
  set l : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hC : 0 < 𝓜.C := zero_lt_one.trans_le 𝓜.one_le_C
  set ρ := δ / 2 / 𝓜.C
  have hρ0 : 0 < ρ := by positivity
  have hρδ : ρ ≤ δ / 𝓜.C := div_le_div_of_nonneg_right (by linarith) hC.le
  set Γ' : ℕ → Set (Cn n) := fun j ↦ 𝓜.pull (x j) (k j) (Λ (k j))
  have hsepΓ : ∀ j, IsSep (δ / 𝓜.C) (Γ' j) := fun j ↦
    𝓜.isSep_pull (mem_univ _) (hk j) (hsep j)
  obtain ⟨Γ, hΓ, hweak⟩ := exists_tendstoWeakly l (div_pos hδ hC) (.of_forall hsepΓ)
  have hΓρ : IsSep ρ Γ := fun u hu v hv huv ↦ hρδ.trans (hΓ u hu v hv huv)
  have hΓs : IsFockInterpolation Γ := 𝓜.isFockInterpolation_of_tendstoWeakly (κ := k) (x := x)
    (Λ := fun j ↦ Λ (k j)) (hkT.mono_left hl) (fun _ ↦ mem_univ _) hδ hint hΓ hweak
  have h0Γ' : ∀ j, (0 : Cn n) ∈ Γ' j := fun j ↦ by
    refine ⟨mem_ball_self (mul_pos 𝓜.r₀_pos (Real.sqrt_pos.2 (by exact_mod_cast hk j))), ?_⟩
    rw [LocalModel.T, smul_zero, 𝓜.T_zero _ (mem_univ _)]
    exact hxΛ j
  have h0Γ : (0 : Cn n) ∈ Γ := by
    by_contra h0
    obtain ⟨u, hu, hball⟩ : ∃ u : ℝ, 0 < u ∧ ∀ σ ∈ Γ, u ≤ dist 0 σ := by
      have hfin := (hΓ.finite_inter_closedBall (div_pos hδ hC) 1)
      have hcl : IsClosed (Γ ∩ closedBall 0 1) := hfin.isClosed
      obtain ⟨u, hu, hsub⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl 0 fun h ↦ h0 h.1
      refine ⟨min u 1, lt_min hu one_pos, fun σ hσ ↦ not_lt.1 fun h ↦ ?_⟩
      rw [dist_comm] at h
      exact hsub (mem_ball.2 (h.trans_le (min_le_left _ _)))
        ⟨hσ, mem_closedBall.2 (h.le.trans (min_le_right _ _))⟩
    obtain ⟨j, hj⟩ := (TendstoWeakly.eventually_forall (div_pos hδ hC) (.of_forall hsepΓ) hweak
      0 hu).exists
    obtain ⟨σ, hσ, hd⟩ := hj 0 (h0Γ' j) (by simp)
    exact absurd (hball σ hσ) (not_le.2 hd)
  have hsepΓ' : ∀ j, IsSep ρ (Γ' j) := fun j u hu v hv huv ↦
    hρδ.trans (hsepΓ j u hu v hv huv)
  have hsepj : ∀ j, IsSep ρ (𝓜.pull (x j) (k' j) (Λ (k j))) := fun j ↦
    𝓜.isSep_pull (mem_univ _) (hk' j) (hsep' j)
  obtain ⟨w, hw, hwR⟩ := 𝓜.exists_tracking (l := (l : Filter ℕ)) (κ := k) (κ' := k') (x := x)
    (Λ := fun j ↦ (Λ (k j) : Set X)) hρ0 hk hk' (tendsto_sqrt_div_sqrt (hratio.mono_left hl))
    hsepΓ' hsepj hΓρ hweak
  set β' : Cn n → ℕ → ℂ := fun σ j ↦ a j (𝓜.T (x j) (k' j) (w σ j)) *
    ((‖𝓜.fr (x j) (k' j) (w σ j)‖ : ℂ) / conj (𝓜.fr (x j) (k' j) (w σ j))) with hβ'
  have hnorm : ∀ σ j, w σ j ∈ 𝓜.pull (x j) (k' j) (Λ (k j)) →
      ‖β' σ j‖ = ‖a j (𝓜.T (x j) (k' j) (w σ j))‖ := fun σ j hj ↦ by
    obtain ⟨ε, -, -, h4⟩ := 𝓜.exists_norm_fr (mem_univ (x j)) (hk' j)
      (mem_ball_zero_iff.1 hj.1)
    have h5 : ‖𝓜.fr (x j) (k' j) (w σ j)‖ ≠ 0 := h4 ▸ (Real.exp_pos _).ne'
    simp only [hβ', norm_mul, norm_div, Complex.norm_real, norm_norm, RCLike.norm_conj,
      div_self h5, mul_one]
  have hex : ∀ σ ∈ Γ, ∃ v : ℂ, ‖v‖ ≤ 1 ∧ Tendsto (β' σ) l (𝓝 v) := by
    intro σ hσ
    have hmem : closedBall (0 : ℂ) 1 ∈ l.map (β' σ) := by
      refine Ultrafilter.mem_map.2 ?_
      filter_upwards [(hw σ hσ).2] with j hj
      rw [mem_preimage, mem_closedBall_zero_iff, hnorm σ j hj]
      exact ha1 j _ hj.2
    obtain ⟨v, hv, hle⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds
      (l.map (β' σ)) (le_principal_iff.2 hmem)
    exact ⟨v, mem_closedBall_zero_iff.1 hv, hle⟩
  choose! α hα1 hα using hex
  have h0 : ∀ z, ∑' σ : Γ, α σ * Complex.exp (inner ℂ (σ : Cn n) z) *
      Real.exp (-‖(σ : Cn n)‖ ^ 2 / 2) = 0 := fun z ↦ by
    obtain ⟨K, c, hc, h⟩ := norm_sum_cutoff_le 𝓜 hV hM hP (l := (l : Filter ℕ)) hδ hk' hsep'
      (hk'T.mono_left hl) ha1 (hη.mono_left hl) hsmall hw hwR hα z
    exact tsum_eq_zero_of_cutoff hρ0 hΓρ hα1 z hc h
  have hα0 : α 0 = 0 := hΓs.eq_zero hα1 h0 0 h0Γ
  have h1 : Tendsto (fun j ↦ ‖β' 0 j‖) l (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨hw0, hwm⟩ := hw 0 h0Γ
    filter_upwards [hwm, Metric.tendsto_nhds.1 hw0 ρ hρ0] with j hj hd
    have h2 : (0 : Cn n) ∈ 𝓜.pull (x j) (k' j) (Λ (k j)) := by
      refine ⟨mem_ball_self (mul_pos 𝓜.r₀_pos (Real.sqrt_pos.2 (by exact_mod_cast hk' j))), ?_⟩
      rw [LocalModel.T, smul_zero, 𝓜.T_zero _ (mem_univ _)]
      exact hxΛ j
    have h3 : w 0 j = 0 := by
      by_contra hne
      exact absurd (hsepj j _ hj _ h2 hne) (not_le.2 hd)
    rw [hnorm 0 j hj, h3, LocalModel.T, smul_zero, 𝓜.T_zero _ (mem_univ _), hax]
  have h2 := tendsto_nhds_unique h1 (hα 0 h0Γ).norm
  rw [hα0, norm_zero] at h2
  exact one_ne_zero h2

/-- The dual inequality of Proposition 3 for an interpolation array, at the levels in
`[(1 - ε) k, k]`. -/
theorem exists_dual_bound (𝓜 : LocalModel S V n univ) (hV : VolumeBounds V (2 * n))
    (hM : 𝓜.HasPeak) (hP : S.IsPositive V n β) {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ)
    (h : S.IsInterpolationArray V n Λ) :
    ∃ ε C : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ k' : ℕ, k' ≤ k →
      (1 - ε) * k ≤ k' → ∀ (a : X → ℂ) (m : ℝ),
        (∀ x, ‖∑ b ∈ Λ k, a b * kernel V (S.H k') x b‖ ≤ m * (k' : ℝ) ^ n) →
          ∀ b ∈ Λ k, ‖a b‖ ≤ C * m := by
  obtain ⟨δ, hδ, hsep⟩ := hΛ
  obtain ⟨kI, C₀, -, hint⟩ := h
  by_contra hcon
  push Not at hcon
  have hex : ∀ j : ℕ, ∃ k k' : ℕ, j + 1 ≤ k ∧ kI ≤ k ∧ k' ≤ k ∧
      (1 - 1 / ((j : ℝ) + 2)) * k ≤ k' ∧ ∃ a : X → ℂ, ∃ x ∈ Λ k, (∀ y ∈ Λ k, ‖a y‖ ≤ 1) ∧
        ‖a x‖ = 1 ∧ ∀ y, ‖∑ b ∈ Λ k, a b * kernel V (S.H k') y b‖ ≤
          ((j : ℝ) + 1)⁻¹ * (k' : ℝ) ^ n := by
    intro j
    have hj2 : (1 : ℝ) / ((j : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    obtain ⟨k, hk, k', hkk, hk'k, a, m, ha, b, hb, hab⟩ :=
      hcon (1 / ((j : ℝ) + 2)) ((j : ℝ) + 1) (by positivity) hj2 (by positivity)
        (max (j + 1) kI) (le_trans (by omega) (le_max_left _ _))
    have hk1 : 1 ≤ k := le_trans (by omega) ((le_max_left _ _).trans hk)
    have hk'0 : (0 : ℝ) < k' :=
      lt_of_lt_of_le (mul_pos (sub_pos.2 hj2) (by exact_mod_cast hk1)) hk'k
    have hKn : (0 : ℝ) < (k' : ℝ) ^ n := pow_pos hk'0 n
    have hm : 0 ≤ m := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (ha b)) hKn
    exact ⟨k, k', (le_max_left _ _).trans hk, (le_max_right _ _).trans hk, hkk, hk'k,
      exists_normalized_of_dual hm (by positivity) hKn.le ha hb hab⟩
  choose k k' hjk hkI hkk hk'k a x hxΛ ha1 hax hsmall using hex
  have hk1 : ∀ j, 1 ≤ k j := fun j ↦ le_trans (by omega) (hjk j)
  have hk0 : ∀ j, (0 : ℝ) < k j := fun j ↦ by exact_mod_cast hk1 j
  have hhalf : ∀ j, (k j : ℝ) / 2 ≤ k' j := fun j ↦ by
    have h1 : (1 : ℝ) / ((j : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have h2 := mul_le_mul_of_nonneg_right (sub_le_sub_left h1 1) (hk0 j).le
    linarith [hk'k j]
  have hk'1 : ∀ j, 1 ≤ k' j := fun j ↦ by
    have : (0 : ℝ) < k' j := lt_of_lt_of_le (half_pos (hk0 j)) (hhalf j)
    exact_mod_cast this
  have hkT : Tendsto k atTop atTop :=
    tendsto_atTop_mono (fun j ↦ (Nat.le_succ j).trans (hjk j)) tendsto_id
  have hk'T : Tendsto k' atTop atTop := by
    refine tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono hhalf ?_)
    exact (tendsto_natCast_atTop_atTop.comp hkT).atTop_div_const two_pos
  have hη : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hratio : Tendsto (fun j ↦ (k' j : ℝ) / k j) atTop (𝓝 1) := by
    have h2 : Tendsto (fun j : ℕ ↦ 1 - 1 / ((j : ℝ) + 2)) atTop (𝓝 1) := by
      have h3 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have h4 := h3.const_sub 1
      rw [sub_zero] at h4
      refine h4.congr fun j ↦ ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds (fun j ↦ ?_)
      fun j ↦ ?_
    · rw [le_div_iff₀ (hk0 j)]
      exact hk'k j
    · rw [div_le_one (hk0 j)]
      exact_mod_cast hkk j
  exact false_of_dual_bound_fails 𝓜 hV hM hP hδ hk1 hk'1 (fun j ↦ hsep _ (hk1 j))
    (fun j ↦ (hsep _ (hk1 j)).half hδ.le (hk1 j) (by
      linarith [hhalf j, Nat.cast_nonneg (α := ℝ) (k' j)]))
    (fun j ↦ hint _ (hkI j)) hkT hk'T hratio hxΛ ha1 hax hη hsmall

/-- A separated sampling array is still sampling at slightly higher levels. With Theorem 3 this
gives the strict inequality for the lower density. -/
theorem exists_sampling_shift (𝓜 : LocalModel S V n univ) (hS : S.IsRegular V n)
    (hP : S.IsPositive V n β) (hM : 𝓜.HasApprox) {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ)
    (h : S.IsSamplingArray V n Λ) :
    ∃ ε A B : ℝ, 0 < ε ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      IsSamplingFor V (S.H (k + ⌊ε * k⌋₊)) (((k + ⌊ε * k⌋₊ : ℕ) : ℝ) ^ n) (Λ k) A B := by
  obtain ⟨ε, C, hε, hC, k₀, -, hsup⟩ := exists_sup_sampling 𝓜 hS hM hΛ h
  obtain ⟨δ₀, hδ₀, hsep⟩ := hΛ
  set δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  obtain ⟨A, C₁, -, hC₁, d₀, -, h1⟩ := isSamplingFor_of_sup hS hP hδ (min_le_right _ _)
  set ε' := min (ε / 4) (1 / 2)
  have hε' : 0 < ε' := lt_min (by positivity) (by norm_num)
  have hε'ε : 2 * ε' ≤ ε := by linarith [min_le_left (ε / 4) (1 / 2)]
  refine ⟨ε', A, C₁ * C ^ 2 * (2 * (1 + ε') / ε') ^ (2 * n), hε',
    max k₀ (max ⌈2 / ε'⌉₊ ⌈(2 * d₀ : ℝ) / ε'⌉₊), fun k hk ↦ ?_⟩
  set d := ⌊ε' * k⌋₊ with hd
  have hk₀ : k₀ ≤ k := (le_max_left _ _).trans hk
  have hk2 : 2 / ε' ≤ k := (Nat.le_ceil _).trans
    (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hk)
  have hkd : (2 * d₀ : ℝ) / ε' ≤ k := (Nat.le_ceil _).trans
    (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hk)
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk2
  have hk1 : 1 ≤ k := by exact_mod_cast hk0
  rw [div_le_iff₀ hε'] at hk2 hkd
  have hdle : (d : ℝ) ≤ ε' * k := Nat.floor_le (by positivity)
  have hdge : ε' * k / 2 ≤ d := by
    have := Nat.lt_floor_add_one (ε' * k)
    rw [← hd] at this
    linarith
  have hd0 : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) hdge
  have hd₀ : d₀ ≤ d := by
    have : (d₀ : ℝ) ≤ d := by linarith
    exact_mod_cast this
  have hsep' : IsSeparatedAt δ (k + d) (Λ k) := fun a ha b hb hab ↦ by
    refine le_trans ?_ (hsep k hk1 a ha b hb hab)
    gcongr
    · exact min_le_left _ _
    · exact Nat.le_add_right _ _
  have h2 : (((k + d) + d : ℕ) : ℝ) ≤ (1 + ε) * k := by
    push_cast
    have := mul_le_mul_of_nonneg_right hε'ε hk0.le
    linarith
  have h3 := h1 d hd₀ (k + d) (Nat.le_add_left _ _) (Λ k) hsep' C
    fun s hs m hm hsm ↦ hsup k hk₀ _ (by omega) h2 s hs m hm hsm
  intro s hs
  refine ⟨(h3 s hs).1, (h3 s hs).2.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity))⟩
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
  rw [div_le_div_iff₀ hd0 hε']
  push_cast
  have h4 := mul_le_mul_of_nonneg_left (show ε' * k ≤ 2 * d by linarith)
    (show 0 ≤ 1 + ε' by positivity)
  have h5 := mul_le_mul_of_nonneg_right
    (show (k : ℝ) + d ≤ (1 + ε') * k by linarith) hε'.le
  linarith

/-- The strict inequality in Corollary 1 for sampling arrays. -/
theorem lt_lowerDensity (𝓜 : LocalModel S V n univ) (hn : 1 ≤ n)
    (hV : VolumeBounds V (2 * n)) (hS : S.IsRegular V n) (hP : S.IsPositive V n β)
    (hM : 𝓜.HasApprox) {ν : Measure X}
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n)) {Λ : ℕ → Finset X}
    (hΛ : IsSeparatedArray Λ) (h : S.IsSamplingArray V n Λ) :
    ENNReal.ofReal (criticalDensity n) < lowerDensity n ν Λ := by
  obtain ⟨ε, A, B, hε, k₀, h'⟩ := exists_sampling_shift 𝓜 hS hP hM hΛ h
  exact lt_lowerDensity_of_sampling_shift hn hV hS hP hν hΛ hε (A := A) (B := B) (k₀ := k₀) h'

/-- **Proposition 5**, in all dimensions: a separated interpolation array is still an interpolation
array at slightly lower levels. -/
theorem exists_interpolation_shift (𝓜 : LocalModel S V n univ) (hV : VolumeBounds V (2 * n))
    (hS : S.IsRegular V n) (hP : S.IsPositive V n β) (hM : 𝓜.HasPeak) {Λ : ℕ → Finset X}
    (hΛ : IsSeparatedArray Λ) (h : S.IsInterpolationArray V n Λ) :
    ∃ ε C : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      IsInterpolationFor V (S.H (k - ⌊ε * k⌋₊)) (((k - ⌊ε * k⌋₊ : ℕ) : ℝ) ^ n) (Λ k) C := by
  obtain ⟨ε, C, hε, hε1, hC, k₀, -, hdual⟩ := exists_dual_bound 𝓜 hV hM hP hΛ h
  obtain ⟨δ₀, hδ₀, hsep⟩ := hΛ
  set ε' := ε / 4 with hε'd
  have hε' : 0 < ε' := by positivity
  have hε'1 : ε' < 1 := by linarith
  have h1ε : 0 < 1 - ε' := by linarith
  have h1ε1 : 0 < 1 - ε := by linarith
  have hs0 : 0 < √(1 - ε') := Real.sqrt_pos.2 h1ε
  have hs1 : √(1 - ε') ≤ 1 := by
    rw [Real.sqrt_le_one]
    linarith
  set δ := min δ₀ 1 * √(1 - ε') with hδd
  have hδ : 0 < δ := mul_pos (lt_min hδ₀ one_pos) hs0
  have hδ1 : δ ≤ 1 := (mul_le_mul (min_le_right _ _) hs1 hs0.le zero_le_one).trans_eq (one_mul 1)
  obtain ⟨C₃, hC₃, k₃, hk₃, h3⟩ := exists_lagrange_of_dual (S := S) hV hP
  obtain ⟨C₄, hC₄, d₀, hd₀, h4⟩ := isInterpolationFor_of_L1 hS hP hδ hδ1
  refine ⟨ε', C₄ * (C₃ * C) ^ 2 * (2 / ε') ^ (2 * n), hε', hε'1,
    max k₀ (max ⌈2 / ε'⌉₊ (max ⌈(2 * d₀ : ℝ) / ε'⌉₊ ⌈(k₃ : ℝ) / (1 - ε)⌉₊)), fun k hk ↦ ?_⟩
  set d := ⌊ε' * k⌋₊ with hd
  have hk₀ : k₀ ≤ k := (le_max_left _ _).trans hk
  have hk2 : 2 / ε' ≤ k := (Nat.le_ceil _).trans
    (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hk)
  have hkd : (2 * d₀ : ℝ) / ε' ≤ k := (Nat.le_ceil _).trans (by
    exact_mod_cast (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hk)
  have hk3 : (k₃ : ℝ) / (1 - ε) ≤ k := (Nat.le_ceil _).trans (by
    exact_mod_cast (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      hk)
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk2
  have hk1 : 1 ≤ k := by exact_mod_cast hk0
  rw [div_le_iff₀ hε'] at hk2 hkd
  rw [div_le_iff₀ h1ε1] at hk3
  have hdle : (d : ℝ) ≤ ε' * k := Nat.floor_le (by positivity)
  have hdge : ε' * k / 2 ≤ d := by
    have := Nat.lt_floor_add_one (ε' * k)
    rw [← hd] at this
    linarith
  have hd0 : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) hdge
  have hd₀ : d₀ ≤ d := by
    have : (d₀ : ℝ) ≤ d := by linarith
    exact_mod_cast this
  have h2d : 2 * d < k := by
    have h5 := mul_lt_mul_of_pos_right (show ε' < 1 / 2 by linarith) hk0
    have : (2 * d : ℝ) < k := by linarith
    exact_mod_cast this
  have hdk : d ≤ k := by omega
  set κ := k - d with hκ
  have hκc : (κ : ℝ) = k - d := by rw [hκ, Nat.cast_sub hdk]
  set k' := κ - d with hk'
  have hk'c : (k' : ℝ) = k - d - d := by rw [hk', Nat.cast_sub (by omega), hκc]
  have hk'low : (1 - ε) * k ≤ k' := by
    have e : ε * k = 4 * (ε' * k) := by rw [hε'd]; ring
    linarith
  have hk3' : k₃ ≤ k' := by
    have : (k₃ : ℝ) ≤ k' := by linarith
    exact_mod_cast this
  have hsep' : IsSeparatedAt δ κ (Λ k) := fun a ha b hb hab ↦ by
    refine le_trans ?_ (hsep k hk1 a ha b hb hab)
    have h6 : √(1 - ε') * √k ≤ √κ := by
      rw [← Real.sqrt_mul h1ε.le]
      refine Real.sqrt_le_sqrt ?_
      linarith
    have h7 : (0 : ℝ) < √k := Real.sqrt_pos.2 hk0
    have h8 : (0 : ℝ) < √κ := lt_of_lt_of_le (mul_pos hs0 h7) h6
    rw [div_le_div_iff₀ h8 h7, hδd, mul_assoc]
    exact mul_le_mul (min_le_left _ _) h6 (by positivity) hδ₀.le
  obtain ⟨L, hL, hL1, hL0, hLi⟩ := h3 k' hk3' (Λ k) (C₃ * 0 + C) (by simpa using hC)
    (by simpa using hdual k hk₀ k' (by omega) hk'low)
  simp only [mul_zero, zero_add] at hLi
  have h5 := h4 d hd₀ κ (by omega) (Λ k) hsep' L (C₃ * C) hL hL1 hL0 hLi
  intro v
  obtain ⟨s, hs, hsv, hsi⟩ := h5 v
  refine ⟨s, hs, hsv, hsi.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity))⟩
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
  rw [div_le_div_iff₀ hd0 hε']
  have h9 := mul_le_mul_of_nonneg_right (show (κ : ℝ) ≤ k by linarith) hε'.le
  linarith

/-- The strict inequality in Corollary 1 for interpolation arrays. -/
theorem upperDensity_lt (𝓜 : LocalModel S V n univ) (hn : 1 ≤ n)
    (hV : VolumeBounds V (2 * n)) (hS : S.IsRegular V n) (hP : S.IsPositive V n β)
    (hM : 𝓜.HasPeak) {ν : Measure X}
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n)) {Λ : ℕ → Finset X}
    (hΛ : IsSeparatedArray Λ) (h : S.IsInterpolationArray V n Λ) :
    upperDensity n ν Λ < ENNReal.ofReal (criticalDensity n) := by
  obtain ⟨ε, C, hε, hε1, k₀, h'⟩ := exists_interpolation_shift 𝓜 hV hS hP hM hΛ h
  exact upperDensity_lt_of_interpolation_shift hn hV hS hP hν hΛ hε hε1 (C := C) (k₀ := k₀) h'

end LocalModel

end FM
