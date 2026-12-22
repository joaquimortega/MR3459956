/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Fock.OneVariable
public import FeketeManifolds.Abstract.Levels
public import FeketeManifolds.Model.OneDim.Lagrange
import FeketeManifolds.Model.TwoLevels

/-!
# Dimension one: the density condition (52) gives interpolation (p. 460)

The function of the Bargmann–Fock space given by the sparseness of `Σ` at a slightly lower level,
the almost Lagrange sections of `Model.OneDim.Lagrange`, and the peaking factors
`Π_e(·, a)² / Π_e(a, a)²` give the almost Lagrange family of Proposition 2.
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace FM

namespace LocalModel

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure] {S : SectionSystem X}
  {β a : X → ℝ}

/-- The finitely many radii `ρ i = q ^ i ρ₀` cover the radii between `ρ₁` and `ρ₀`, up to the
factor `q`. -/
private lemma exists_radius {q ρ₀ ρ r : ℝ} {I : ℕ} (hρ₀ : 0 < ρ₀) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hI : q ^ I * ρ₀ ≤ ρ) (hρ : ρ ≤ r) (hr : r ≤ ρ₀) :
    ∃ i ∈ Finset.range (I + 1), q * r ≤ q ^ i * ρ₀ ∧ q ^ i * ρ₀ ≤ r := by
  have hex : ∃ i, q ^ i * ρ₀ ≤ r := ⟨I, hI.trans hρ⟩
  classical
  refine ⟨Nat.find hex, Finset.mem_range.2 (Nat.lt_succ_of_le
    (Nat.find_min' hex (hI.trans hρ))), ?_, Nat.find_spec hex⟩
  rcases hn : Nat.find hex with _ | n
  · rw [pow_zero, one_mul]
    have hr0 : 0 ≤ r := by
      have h := Nat.find_spec hex
      rw [hn, pow_zero, one_mul] at h
      linarith
    exact (mul_le_of_le_one_left hr0 hq1.le).trans hr
  · have h := Nat.find_min hex (show n < Nat.find hex by omega)
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left (not_le.1 h).le hq0

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- The sets `Σ` of a slightly lower level are sparse. -/
private lemma encard_ball_le (𝓜 : LocalModel S V 1 univ) (x : X) {k k' : ℕ} (hk' : 1 ≤ k')
    (hk1 : 1 ≤ k) {t : ℝ} (hkk : √(k : ℝ) ≤ t * √k') {Λ : Finset X}
    {M c q η R ρ ρ₀ : ℝ} (hc : 0 < c) (hc1 : c < 1) (hq0 : 0 < q) (hq4 : q ^ 4 = 1 - c / 2)
    (htq : t * q = (1 + q) / 2) (hR : 0 < R) (hρ₀ : ρ ≤ ρ₀)
    (hqr : q * (q * R) ≤ ρ) (hir : ρ ≤ q * R) (hη : η ≤ (1 - q) / 2 * R)
    (hcount : ∀ z : Cn 1, ‖z‖ ≤ t * (M + ρ₀) →
      ((𝓜.pull x k Λ ∩ ball z (R - η)).ncard : ℝ) ≤ (1 - c) * R ^ 2) (z : Cn 1) :
    (((𝓜.pull x k' Λ ∩ ball 0 M) ∩ ball z ρ).encard : ℝ≥0∞) ≤
      ENNReal.ofReal ((1 - c / 2) * ρ ^ 2) := by
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk1)
  have hsk' : 0 < √(k' : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk')
  have hc2 : 0 < 1 - c / 2 := by linarith
  set Γ := 𝓜.pull x k' Λ ∩ ball 0 M
  have hfin : (Γ ∩ ball z ρ).Finite :=
    ((𝓜.finite_pull (mem_univ x) k' _).inter_of_left _).inter_of_left _
  have : 0 ≤ ρ := (mul_pos hq0 (mul_pos hq0 hR)).le.trans hqr
  have hreal : ((Γ ∩ ball z ρ).ncard : ℝ) ≤ (1 - c / 2) * ρ ^ 2 := by
    by_cases hz : ‖z‖ ≤ M + ρ₀
    swap
    · have : Γ ∩ ball z ρ = ∅ := by
        refine eq_empty_of_forall_notMem fun w hw ↦ hz ?_
        have h1 := mem_ball_zero_iff.1 hw.1.2
        have h2 := mem_ball.1 hw.2
        rw [dist_eq_norm, norm_sub_rev] at h2
        have h3 := norm_le_norm_add_norm_sub' z w
        linarith
      rw [this, ncard_empty, Nat.cast_zero]
      positivity
    set τ := √(k : ℝ) / √k' with hτ
    have hτ0 : 0 < τ := div_pos hsk hsk'
    have hτt : τ ≤ t := by
      rw [hτ, div_le_iff₀ hsk']
      exact hkk
    have ht0 : 0 ≤ t := hτ0.le.trans hτt
    have hτz : ‖τ • z‖ ≤ t * (M + ρ₀) := by
      rw [norm_smul, Real.norm_of_nonneg hτ0.le]
      exact mul_le_mul hτt hz (norm_nonneg _) ht0
    have hrad : τ * (q * R) ≤ R - η := by
      have h1 : τ * (q * R) ≤ (1 + q) / 2 * R := by
        rw [← mul_assoc, ← htq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτt hq0.le) hR.le
      linarith
    have hmaps : MapsTo (fun w : Cn 1 ↦ τ • w) (Γ ∩ ball z ρ)
        (𝓜.pull x k Λ ∩ ball (τ • z) (R - η)) := by
      rintro w ⟨hw, hwz⟩
      refine ⟨𝓜.smul_mem_pull hk' hk1 hw.1, ?_⟩
      rw [mem_ball, dist_smul₀, Real.norm_of_nonneg hτ0.le]
      exact (mul_lt_mul_of_pos_left ((mem_ball.1 hwz).trans_le hir) hτ0).trans_le hrad
    have h1 := ncard_le_ncard_of_injOn _ hmaps (smul_right_injective (Cn 1) hτ0.ne').injOn
      ((𝓜.finite_pull (mem_univ x) k _).inter_of_left _)
    refine (Nat.cast_le.2 h1).trans ((hcount _ hτz).trans ?_)
    have h2 : q * R ≤ ρ / q := by
      rw [le_div_iff₀ hq0, mul_comm]
      exact hqr
    have h3 : R ≤ ρ / q ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ hq0] at h2
      linarith
    have h4 := pow_le_pow_left₀ hR.le h3 2
    rw [div_pow ρ, ← pow_mul q, show 2 * 2 = 4 from rfl, hq4] at h4
    refine (mul_le_mul_of_nonneg_left h4 (by linarith)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ hc2]
    have := mul_nonneg (sq_nonneg (c / 2)) (sq_nonneg ρ)
    linarith
  rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hreal

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- The interpolating functions of the Bargmann–Fock space for the sets `Σ` at a slightly lower
level. -/
private lemma exists_fock_lagrange (𝓜 : LocalModel S V 1 univ) (hiso : 𝓜.IsIsotropic a)
    {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ) {c r : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hr : 0 < r)
    (hsp : ∀ M η : ℝ, 0 ≤ M → 0 < η → ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ k ≥ k₁, ∀ y : X,
      ∀ z : Cn 1, ‖z‖ ≤ M → ((𝓜.pull y k (Λ k) ∩ ball z (r / a y - η)).ncard : ℝ) ≤
        (1 - c) * (r / a y) ^ 2) :
    ∃ t δ C₀ : ℝ, 1 < t ∧ 0 < δ ∧ 0 ≤ C₀ ∧ ∀ M : ℝ, 1 ≤ M → ∃ k₁ : ℕ, 1 ≤ k₁ ∧
      ∀ k ≥ k₁, ∀ k' : ℕ, 1 ≤ k' → (k : ℝ) ≤ t ^ 2 * k' →
        IsSeparatedAt δ k' (Λ k) ∧ ∀ x ∈ Λ k, ∃ f : Cn 1 → ℂ, Differentiable ℂ f ∧ f 0 = 1 ∧
          fockSq f ≤ ENNReal.ofReal C₀ ∧
          ∀ σ ∈ 𝓜.pull x k' (Λ k), ‖σ‖ < M → σ ≠ 0 → f σ = 0 := by
  have hC : 0 < 𝓜.C := one_pos.trans_le 𝓜.one_le_C
  have hsC : 0 < √𝓜.C := Real.sqrt_pos.2 hC
  obtain ⟨δ₀, hδ₀, hsep⟩ := hΛ
  -- `q ^ 4 = 1 - c / 2`
  set q := √(√(1 - c / 2)) with hqdef
  have hc2 : 0 < 1 - c / 2 := by linarith
  have hq0 : 0 < q := Real.sqrt_pos.2 (Real.sqrt_pos.2 hc2)
  have hq1 : q < 1 := by
    rw [hqdef, Real.sqrt_lt' one_pos, one_pow, Real.sqrt_lt' one_pos, one_pow]
    linarith
  have hq4 : q ^ 4 = 1 - c / 2 := by
    rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, hqdef, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hc2.le]
  set t := (1 + q) / (2 * q) with ht
  have ht1 : 1 < t := by
    rw [ht, one_lt_div (by positivity)]
    linarith
  have htq : t * q = (1 + q) / 2 := by rw [ht]; field_simp
  have ht0 : 0 < t := one_pos.trans ht1
  set ρ₀ := q * (r * √𝓜.C) with hρ₀def
  have hρ₀ : 0 < ρ₀ := by positivity
  obtain ⟨I, hI⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hC) hq1
  have hC₀ := fun i : ℕ ↦ exists_lagrange_of_sparse (δ := δ₀ / t / 𝓜.C) (r := q ^ i * ρ₀)
    (c := c / 2) (by positivity) (by positivity) (half_pos hc)
  choose Ci hCi hlag using hC₀
  set C₀ := ∑ i ∈ Finset.range (I + 1), Ci i
  refine ⟨t, δ₀ / t, C₀, ht1, by positivity, Finset.sum_nonneg fun i _ ↦ (hCi i).le,
    fun M hM ↦ ?_⟩
  set η := (1 - q) * (r * (√𝓜.C)⁻¹) / 2 with hη
  have hη0 : 0 < η := by
    have : 0 < 1 - q := by linarith
    positivity
  obtain ⟨k₁, hk₁, hcount⟩ := hsp (t * (M + ρ₀)) η (by positivity) hη0
  refine ⟨k₁, hk₁, fun k hk k' hk' hkt ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₁.trans hk
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk1)
  have hsk' : 0 < √(k' : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk')
  have hkk : √(k : ℝ) ≤ t * √k' := by
    refine (Real.sqrt_le_sqrt hkt).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht0.le]
  have hsep' : IsSeparatedAt (δ₀ / t) k' (Λ k) := fun x hx y hy hxy ↦ by
    refine le_trans ?_ (hsep k hk1 x hx y hy hxy)
    rw [div_div]
    exact div_le_div_of_nonneg_left hδ₀.le hsk hkk
  refine ⟨hsep', fun x hx ↦ ?_⟩
  set Γ := 𝓜.pull x k' (Λ k) ∩ ball 0 M
  have hΓfin : Γ.Finite := (𝓜.finite_pull (mem_univ x) k' _).inter_of_left _
  have hΓsep : IsSep (δ₀ / t / 𝓜.C) Γ := fun u hu v hv huv ↦
    𝓜.isSep_pull (mem_univ x) hk' hsep' u hu.1 v hv.1 huv
  have h0 : (0 : Cn 1) ∈ Γ := by
    refine ⟨⟨mem_ball_self (mul_pos 𝓜.r₀_pos hsk'), ?_⟩, mem_ball_self (by linarith)⟩
    rw [𝓜.T_zero']
    exact hx
  obtain ⟨ha1, ha2, -⟩ := 𝓜.le_isotropic hiso rfl x
  have ha0 : 0 < a x := (hiso.1 x (mem_univ x)).1
  have hηR : η ≤ (1 - q) / 2 * (r / a x) := by
    have h2 : r * (√𝓜.C)⁻¹ ≤ r / a x := by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hr.le (hiso.1 x (mem_univ x)).1
        (𝓜.le_isotropic hiso rfl x).2.1
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (1 - q) / 2 by linarith)
    rw [hη]
    linarith
  set r' := q * (r / a x)
  have hra : r / a x ≤ r * √𝓜.C := by
    rw [div_le_iff₀ ha0]
    have := mul_le_mul_of_nonneg_left ha1 (mul_nonneg hr.le hsC.le)
    rwa [mul_assoc r, mul_inv_cancel₀ hsC.ne', mul_one] at this
  have hr'0 : r' ≤ ρ₀ := mul_le_mul_of_nonneg_left hra hq0.le
  have hIr : q ^ I * ρ₀ ≤ q * (r / √𝓜.C) := by
    have h1 := mul_le_mul_of_nonneg_right hI.le hρ₀.le
    refine h1.trans_eq ?_
    have e : 𝓜.C = √𝓜.C * √𝓜.C := (Real.mul_self_sqrt hC.le).symm
    rw [hρ₀def]
    conv_lhs => arg 1; rw [e]
    field_simp
  obtain ⟨i, hi, hqr, hir⟩ := exists_radius hρ₀ hq0.le hq1 hIr
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hr.le ha0 ha2) hq0.le) hr'0
  set ρ := q ^ i * ρ₀
  have hcount' := 𝓜.encard_ball_le x hk' hk1 hkk (M := M) (c := c) (q := q) (t := t)
    (η := η) (R := r / a x) (ρ := ρ) (Λ := Λ k) (ρ₀ := ρ₀) hc hc1 hq0 hq4 htq
    (div_pos hr ha0) (hir.trans hr'0) hqr hir hηR (hcount k hk x)
  obtain ⟨f, hf, hf0, hfz, hfn⟩ := hlag i Γ hΓfin hΓsep hcount' 0 h0
  refine ⟨f, hf, ?_, hfn.trans (ENNReal.ofReal_le_ofReal ?_),
    fun σ hσ hσM hσ0 ↦ hfz σ ⟨hσ, mem_ball_zero_iff.2 hσM⟩ hσ0⟩
  · rw [hf0, norm_zero]
    norm_num
  · exact Finset.single_le_sum (fun j _ ↦ (hCi j).le) hi

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V]
  [V.IsOpenPosMeasure] in
/-- Schur's test for the condition (iv) of Proposition 2. -/
private lemma integral_norm_sq_sum_le {Λ : Finset X} {s : X → X → ℂ} {B I : ℝ}
    (hs : ∀ x ∈ Λ, Integrable (fun y ↦ ‖s x y‖) V) (hB : 0 ≤ B)
    (hsum : ∀ y, ∑ x ∈ Λ, ‖s x y‖ ≤ B) (hint : ∀ x ∈ Λ, ∫ y, ‖s x y‖ ∂V ≤ I) (v : X → ℂ) :
    ∫ y, ‖∑ x ∈ Λ, v x * s x y‖ ^ 2 ∂V ≤ B * I * ∑ x ∈ Λ, ‖v x‖ ^ 2 := by
  have hpt : ∀ y, ‖∑ x ∈ Λ, v x * s x y‖ ^ 2 ≤ B * ∑ x ∈ Λ, ‖v x‖ ^ 2 * ‖s x y‖ := by
    intro y
    have h1 : ‖∑ x ∈ Λ, v x * s x y‖ ≤ ∑ x ∈ Λ, ‖v x‖ * ‖s x y‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun x _ ↦ norm_mul _ _)
    have h2 : (∑ x ∈ Λ, ‖v x‖ * ‖s x y‖) ^ 2 ≤
        (∑ x ∈ Λ, ‖s x y‖) * ∑ x ∈ Λ, ‖v x‖ ^ 2 * ‖s x y‖ :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ ↦ norm_nonneg _)
        (fun _ _ ↦ by positivity) fun _ _ ↦ le_of_eq (by ring)
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans ?_)
    exact mul_le_mul_of_nonneg_right (hsum y) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hRi : Integrable (fun y ↦ B * ∑ x ∈ Λ, ‖v x‖ ^ 2 * ‖s x y‖) V :=
    (integrable_finsetSum _ fun x hx ↦ (hs x hx).const_mul _).const_mul _
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hRi
    (ae_of_all _ hpt)).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun x hx ↦ (hs x hx).const_mul _, mul_assoc,
    Finset.mul_sum (a := I)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx ↦ ?_) hB
  rw [integral_const_mul, mul_comm I]
  exact mul_le_mul_of_nonneg_left (hint x hx) (sq_nonneg _)

/-- The `L¹` norm of a function bounded by the square of the normalised kernel. -/
private lemma integral_le_of_kernel {e : ℕ} {x : X} {s : X → ℂ} {K c₁ ε k : ℝ} (hK : 0 ≤ K)
    (hc₁ : 0 < c₁) (hε : 0 < ε) (hk : 0 < k) (hdiag : c₁ * (ε * k) ≤ ‖kernel V (S.H e) x x‖)
    (hD : kernel V (S.H e) x x ≠ 0) (hs : Integrable (fun y ↦ ‖s y‖) V)
    (hle : ∀ y, ‖s y‖ ≤ 2 * K / ‖kernel V (S.H e) x x‖ ^ 2 * ‖kernel V (S.H e) x y‖ ^ 2) :
    ∫ y, ‖s y‖ ∂V ≤ 2 * K / (c₁ * ε) / k ^ 1 := by
  have hKi : Integrable (fun y ↦ ‖kernel V (S.H e) x y‖ ^ 2) V :=
    (((continuous_norm_kernel (S.isSectionSpace e)).comp
      (continuous_const.prodMk continuous_id)).pow 2).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  refine (integral_mono hs (hKi.const_mul _) hle).trans ?_
  have hself : ‖kernel V (S.H e) x x‖ = ∫ y, ‖kernel V (S.H e) x y‖ ^ 2 ∂V := by
    rw [integral_norm_kernel_sq (S.isSectionSpace e)]
  have h1 : 0 < ‖kernel V (S.H e) x x‖ := norm_pos_iff.2 hD
  rw [integral_const_mul, ← hself, pow_one, div_div, sq, ← div_div, div_mul_cancel₀ _ h1.ne']
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  rwa [mul_assoc]

/-- The conditions of Proposition 2 for the family `g_a Π_e(·, a)² / (g_a(a) Π_e(a, a)²)`. -/
private lemma isInterpolationFor_of_peak {k k' e : ℕ} (hk : k' + e + e = k)
    (hk0 : 0 < k) {Λ : Finset X} {g : X → X → ℂ} (hg : ∀ x ∈ Λ, g x ∈ S.H k')
    {K M Q B c₃ ε c₁ : ℝ} (hK : 0 < K) (hM : 0 < M) (hQ : 0 < Q) (hB : 0 < B) (hε : 0 < ε)
    (hc₁ : 0 < c₁) (hgx : ∀ x ∈ Λ, 1 / 2 ≤ ‖g x x‖) (hgK : ∀ x ∈ Λ, ∀ y, ‖g x y‖ ≤ K)
    (hgM : ∀ x ∈ Λ, ∀ p ∈ Λ, p ≠ x → ‖g x p‖ ≤ K / M)
    (hsmall : 2 * K * Q * B / M ≤ 1 / 2)
    (hdiag : ∀ x, c₁ * (e : ℝ) ≤ ‖kernel V (S.H e) x x‖) (he : ε * k ≤ e)
    (hdec : ∀ x y, (‖kernel V (S.H e) x y‖ / ‖kernel V (S.H e) y y‖) ^ 2 ≤
      Q * Real.exp (-c₃ * √k * dist x y))
    (hsum : ∀ x, ∑ b ∈ Λ, Real.exp (-c₃ * √k * dist x b) ≤ B) :
    IsInterpolationFor V (S.H k) ((k : ℝ) ^ 1) Λ (4 * (2 * K * Q * B * (2 * K / (c₁ * ε)))) := by
  classical
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have he0 : (0 : ℝ) < e := (mul_pos hε hkR).trans_le he
  set P : X → X → ℂ := fun x y ↦ kernel V (S.H e) y x / kernel V (S.H e) x x with hP
  set s : X → X → ℂ := fun x y ↦ g x y / g x x * P x y ^ 2 with hs
  have hD : ∀ x, kernel V (S.H e) x x ≠ 0 := fun x ↦
    norm_pos_iff.1 ((mul_pos hc₁ he0).trans_le (hdiag x))
  have hg0 : ∀ x ∈ Λ, g x x ≠ 0 := fun x hx ↦
    norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (hgx x hx))
  have hmem : ∀ x ∈ Λ, s x ∈ S.H k := by
    intro x hx
    have h := S.mul_mem _ _ _ (S.mul_mem _ _ _ (hg x hx) _ (kernel_mem (V := V) (H := S.H e) x))
      _ (kernel_mem (V := V) (H := S.H e) x)
    rw [hk] at h
    have e1 : s x = (g x x * kernel V (S.H e) x x ^ 2)⁻¹ • (g x *
        (fun y ↦ kernel V (S.H e) y x) * fun y ↦ kernel V (S.H e) y x) := by
      funext y
      simp only [hs, hP, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      ring
    rw [e1]
    exact Submodule.smul_mem _ _ h
  have hsym : ∀ x y, ‖P x y‖ ^ 2 =
      (‖kernel V (S.H e) x y‖ / ‖kernel V (S.H e) x x‖) ^ 2 := fun x y ↦ by
    simp only [hP, norm_div]
    rw [← conj_kernel (V := V) (H := S.H e) x y, RCLike.norm_conj]
  have hPdec : ∀ x y, ‖P x y‖ ^ 2 ≤ Q * Real.exp (-c₃ * √k * dist y x) := fun x y ↦ by
    have := hdec y x
    simpa only [hP, norm_div] using this
  have hnorm : ∀ x ∈ Λ, ∀ y, ‖s x y‖ ≤ 2 * ‖g x y‖ * ‖P x y‖ ^ 2 := by
    intro x hx y
    simp only [hs, norm_mul, norm_div, norm_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hgx x hx))]
    have := mul_le_mul_of_nonneg_left (hgx x hx) (show 0 ≤ 2 * ‖g x y‖ by positivity)
    linarith
  have hbd : ∀ x ∈ Λ, ∀ y, ‖s x y‖ ≤ 2 * K * Q * Real.exp (-c₃ * √k * dist y x) := by
    intro x hx y
    refine (hnorm x hx y).trans ((mul_le_mul (mul_le_mul_of_nonneg_left (hgK x hx y) zero_le_two)
      (hPdec x y) (sq_nonneg _) (by positivity)).trans_eq (by ring))
  have hoff : ∀ x ∈ Λ, ∀ p ∈ Λ, p ≠ x →
      ‖s x p‖ ≤ 2 * K * Q / M * Real.exp (-c₃ * √k * dist p x) := by
    intro x hx p hp hpx
    refine (hnorm x hx p).trans ((mul_le_mul (mul_le_mul_of_nonneg_left (hgM x hx p hp hpx)
      zero_le_two) (hPdec x p) (sq_nonneg _) (by positivity)).trans_eq (by ring))
  have hsum' : ∀ x, ∑ b ∈ Λ, Real.exp (-c₃ * √k * dist b x) ≤ B := fun x ↦ by
    simpa only [dist_comm x] using hsum x
  have hsmall' : 2 * K * Q / M * B ≤ 1 / 2 := by
    refine le_of_eq_of_le ?_ hsmall
    ring
  have hsint : ∀ x ∈ Λ, Integrable (fun y ↦ ‖s x y‖) V := fun x hx ↦
    ((S.isSectionSpace k).continuous_norm (hmem x hx)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hint : ∀ x ∈ Λ, ∫ y, ‖s x y‖ ∂V ≤ 2 * K / (c₁ * ε) / (k : ℝ) ^ 1 := by
    intro x hx
    refine integral_le_of_kernel hK.le hc₁ hε hkR ((hdiag x).trans' ?_) (hD x) (hsint x hx)
      fun y ↦ ?_
    · exact mul_le_mul_of_nonneg_left he hc₁.le
    refine (hnorm x hx y).trans ?_
    rw [hsym, div_pow]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgK x hx y) zero_le_two)
      (by positivity)).trans_eq ?_
    ring
  refine isInterpolationFor_of_almost_lagrange (s := s) (by positivity) (by positivity) hmem
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun p hp ↦ ?_) fun v ↦ ?_
  · simp only [hs, hP, div_self (hg0 x hx), div_self (hD x), one_pow, mul_one]
  · have h1 : ∀ p ∈ Λ.erase x, ‖s x p‖ ≤ 2 * K * Q / M * Real.exp (-c₃ * √k * dist p x) :=
      fun p hp ↦ hoff x hx p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hsmall'
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun _ _ _ ↦ (Real.exp_pos _).le).trans (hsum' x)
  · have h1 : ∀ x ∈ Λ.erase p, ‖s x p‖ ≤ 2 * K * Q / M * Real.exp (-c₃ * √k * dist p x) :=
      fun x hx ↦ hoff x (Finset.mem_of_mem_erase hx) p hp (Finset.ne_of_mem_erase hx).symm
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hsmall'
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun _ _ _ ↦ (Real.exp_pos _).le).trans (hsum p)
  refine (integral_norm_sq_sum_le (B := 2 * K * Q * B) hsint (by positivity) (fun y ↦ ?_)
    hint v).trans_eq (by ring)
  refine (Finset.sum_le_sum fun x hx ↦ hbd x hx y).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hsum y) (by positivity)

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- The decay of the square of the normalised kernel at a level `e ≥ ε k`. -/
private lemma sq_div_kernel_le {e : ℕ} {x y : X} {c₁ c₂ C₂ ε k : ℝ} (hc₁ : 0 < c₁) (hC₂ : 0 < C₂)
    (hc₂ : 0 ≤ c₂) (hε : 0 < ε) (hk : 0 < k) (he : ε * k ≤ e)
    (hd : c₁ * (e : ℝ) ≤ ‖kernel V (S.H e) y y‖)
    (hdec : ‖kernel V (S.H e) x y‖ ≤ C₂ * e * Real.exp (-c₂ * √e * dist x y)) :
    (‖kernel V (S.H e) x y‖ / ‖kernel V (S.H e) y y‖) ^ 2 ≤
      (C₂ / c₁) ^ 2 * Real.exp (-(2 * c₂ * √ε) * √k * dist x y) := by
  have he0 : (0 : ℝ) < e := (mul_pos hε hk).trans_le he
  have h3 : ‖kernel V (S.H e) x y‖ / ‖kernel V (S.H e) y y‖ ≤
      C₂ / c₁ * Real.exp (-c₂ * √e * dist x y) := by
    rw [div_le_iff₀ ((mul_pos hc₁ he0).trans_le hd)]
    refine hdec.trans ?_
    have h4 := mul_le_mul_of_nonneg_left hd
      (show 0 ≤ C₂ / c₁ * Real.exp (-c₂ * √e * dist x y) by positivity)
    refine le_trans (le_of_eq ?_) h4
    field_simp
  refine (pow_le_pow_left₀ (by positivity) h3 2).trans ?_
  rw [mul_pow, ← Real.exp_natCast_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
  have h5 : √ε * √k ≤ √e := by
    rw [← Real.sqrt_mul hε.le]
    exact Real.sqrt_le_sqrt he
  have h6 := mul_le_mul_of_nonneg_left h5
    (show 0 ≤ 2 * c₂ * dist x y from mul_nonneg (mul_nonneg zero_le_two hc₂) dist_nonneg)
  push_cast
  linarith

/-- Under the condition (52), in coordinates, `Λ` is an interpolation array. -/
theorem isInterpolationArray_of_sparse (𝓜 : LocalModel S V 1 univ) (hV : VolumeBounds V 2)
    (hS : S.IsRegular V 1) (hP : S.IsPositive V 1 β) (hA : 𝓜.HasApprox)
    (hiso : 𝓜.IsIsotropic a) {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ) {c r : ℝ} (hc : 0 < c)
    (hc1 : c < 1) (hr : 0 < r)
    (hsp : ∀ M η : ℝ, 0 ≤ M → 0 < η → ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ k ≥ k₁, ∀ y : X,
      ∀ z : Cn 1, ‖z‖ ≤ M → ((𝓜.pull y k (Λ k) ∩ ball z (r / a y - η)).ncard : ℝ) ≤
        (1 - c) * (r / a y) ^ 2) :
    S.IsInterpolationArray V 1 Λ := by
  classical
  obtain ⟨t, δ, C₀, ht, hδ, hC₀, hfock⟩ := 𝓜.exists_fock_lagrange hiso hΛ hc hc1 hr hsp
  obtain ⟨K, hK, hlag⟩ := 𝓜.exists_almost_lagrange hS hA hδ hC₀
  obtain ⟨c₁, _, hc₁, -, k₁, -, hdiag⟩ := hP.diag
  obtain ⟨c₂, C₂, hc₂, hC₂, k₂, -, hdec⟩ := hP.decay
  -- the levels `k' = k - 2 e`, `e ≈ ε₁ k`
  set ε₁ := min ((1 - (t ^ 2)⁻¹) / 2) (1 / 4) with hε₁
  have ht2 : (t ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ ht two_ne_zero)
  have hε₁0 : 0 < ε₁ := lt_min (by linarith) (by norm_num)
  set c₃ := 2 * c₂ * √(ε₁ / 2)
  have hc₃0 : 0 < c₃ := mul_pos (by positivity) (Real.sqrt_pos.2 (half_pos hε₁0))
  set Q := (C₂ / c₁) ^ 2
  have hQ : 0 < Q := by positivity
  obtain ⟨δ₀, hδ₀, hsep⟩ := id hΛ
  obtain ⟨B, hB, k₃, -, hsum⟩ := exists_sum_exp_dist_le (n := 1) (V := V) hV hc₃0 hδ₀
  set M := max 2 (max (2 * K) (4 * K * Q * B))
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  have hMK : 2 * K ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMQ : 4 * K * Q * B ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨k₄, hk₄, hfock'⟩ := hfock M (by linarith)
  obtain ⟨k₅, hk₅, hlag'⟩ := hlag M hM2
  set N : ℕ := max k₃ (max k₄ (max (2 * k₅) (max ⌈2 * (k₁ + 1) / ε₁⌉₊
    ⌈2 * (k₂ + 1) / ε₁⌉₊)))
  refine ⟨N, 4 * (2 * K * Q * B * (2 * K / (c₁ * (ε₁ / 2)))), by positivity, fun k hk ↦ ?_⟩
  simp only [N, ge_iff_le, max_le_iff] at hk
  obtain ⟨hk3, hk4, hk5, hkd, hke⟩ := hk
  have hk1 : 1 ≤ k := hk₄.trans hk4
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
  set e := ⌊ε₁ * k⌋₊
  have hele : (e : ℝ) ≤ ε₁ * k := Nat.floor_le (by positivity)
  have helt : ε₁ * k < e + 1 := Nat.lt_floor_add_one _
  have hlarge : ∀ n : ℕ, ⌈2 * ((n : ℝ) + 1) / ε₁⌉₊ ≤ k → 2 * ((n : ℝ) + 1) ≤ ε₁ * k := by
    intro n hn
    rw [mul_comm ε₁, ← div_le_iff₀ hε₁0]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h1 := hlarge k₁ hkd
  have h2 := hlarge k₂ hke
  have : (0 : ℝ) ≤ k₁ := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg _
  have heε : ε₁ / 2 * k ≤ e := by linarith
  have hek₁ : k₁ ≤ e := Nat.le_floor (by linarith)
  have hek₂ : k₂ ≤ e := Nat.le_floor (by linarith)
  have h4e : 4 * e ≤ k := by
    have : ε₁ * k ≤ 1 / 4 * k := mul_le_mul_of_nonneg_right (min_le_right _ _) hkR.le
    exact_mod_cast (show (4 : ℝ) * e ≤ k by linarith)
  set k' := k - 2 * e with hk'
  have hkk : k' + e + e = k := by omega
  have hk'5 : k₅ ≤ k' := by omega
  have hk'1 : 1 ≤ k' := hk₅.trans hk'5
  have hkt : (k : ℝ) ≤ t ^ 2 * k' := by
    have h3 : (k' : ℝ) = k - 2 * e := by
      rw [hk', Nat.cast_sub (by omega)]
      push_cast
      ring
    have h4 : 2 * (e : ℝ) ≤ (1 - (t ^ 2)⁻¹) * k := by
      have := mul_le_mul_of_nonneg_right (min_le_left ((1 - (t ^ 2)⁻¹) / 2) (1 / 4)) hkR.le
      rw [← hε₁] at this
      linarith
    have h5 : (t ^ 2)⁻¹ * k ≤ k' := by linarith
    rwa [inv_mul_le_iff₀ (by positivity)] at h5
  obtain ⟨hsep', hf⟩ := hfock' k hk4 k' hk'1 hkt
  have hg : ∀ x ∈ Λ k, ∃ g ∈ S.H k', 1 - K / M ≤ ‖g x‖ ∧ (∀ y, ‖g y‖ ≤ K) ∧
      ∀ p ∈ Λ k, p ≠ x → ‖g p‖ ≤ K / M := fun x hx ↦ by
    obtain ⟨f, hf1, hf2, hf3, hf4⟩ := hf x hx
    exact hlag' k' hk'5 x (Λ k) hsep' hx f hf1 hf2 hf3 hf4
  choose! g hg hgx hgK hgM using hg
  refine isInterpolationFor_of_peak hkk hk1 (g := g) (c₃ := c₃) hg hK hM0 hQ hB (half_pos hε₁0)
    hc₁ (fun x hx ↦ le_trans ?_ (hgx x hx)) hgK hgM ?_
    (fun x ↦ by simpa only [pow_one] using (hdiag e hek₁ x).1) heε (fun x y ↦ ?_)
    (hsum k hk3 (Λ k) (hsep k hk1))
  · have : K / M ≤ 1 / 2 := by
      rw [div_le_iff₀ hM0]
      linarith
    linarith
  · rw [div_le_iff₀ hM0]
    linarith
  · have hd : c₁ * (e : ℝ) ≤ ‖kernel V (S.H e) y y‖ := by
      simpa only [pow_one] using (hdiag e hek₁ y).1
    refine sq_div_kernel_le hc₁ hC₂ hc₂.le (half_pos hε₁0) hkR heε hd ?_
    simpa only [pow_one] using hdec e hek₂ x y

end LocalModel

end FM
