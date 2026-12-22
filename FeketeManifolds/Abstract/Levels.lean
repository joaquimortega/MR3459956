/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Density
public import FeketeManifolds.Abstract.Fekete

/-!
# Changes of level: Propositions 1 to 4 of Section 9, for section systems of any dimension

## Implementation notes

* Proposition 1: the factors `|Q_a|` of Lemma 6 are estimated by `|ab| ≤ (|a|² + |b|²) / 2`.
* Proposition 2: Schur's test gives directly `‖c‖² ≤ 4 ‖v‖²` for the solution of `R E c = v`, so
  the operator is injective, hence invertible; no Neumann series is written.
* Proposition 3: the Hahn–Banach extension and the description of the unit ball of the dual space
  are merged into one separation argument in `ℂ^Λ`, for the vectors `(Π(x, b))_{b ∈ Λ}`.
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology Pointwise

namespace FM

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure] {S : SectionSystem X} {n : ℕ}
  {β : X → ℝ}

omit [V.IsOpenPosMeasure] in
/-- An interpolation set is separated (from Lemma 4 and (10)). -/
theorem exists_isSeparatedAt_of_interpolation (hS : S.IsRegular V n) (C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ k : ℕ, 1 ≤ k → ∀ Λ : Finset X,
      IsInterpolationFor V (S.H k) ((k : ℝ) ^ n) Λ C → IsSeparatedAt δ k Λ := by
  classical
  obtain ⟨C₂, hC₂, hsub⟩ := hS.submean 2 one_le_two
  obtain ⟨CL, hCL, hlip⟩ := hS.lipschitz
  set C' := max C 1
  have hC'0 : 0 < C' := lt_max_of_lt_right one_pos
  set M := √(C₂ * C')
  have : 0 < M := Real.sqrt_pos.2 (by positivity)
  refine ⟨min 1 (CL * M)⁻¹, lt_min one_pos (by positivity), min_le_left _ _,
    fun k hk Λ hΛ a ha b hb hab ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨s, hs, hval, hint⟩ := hΛ fun x ↦ if x = a then 1 else 0
  have hsum : ∑ x ∈ Λ, ‖if x = a then (1 : ℂ) else 0‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single_of_mem a ha fun x _ hx ↦ by simp [hx]]
    simp
  have hint' : ∫ x, ‖s x‖ ^ 2 ∂V ≤ C' / (k : ℝ) ^ n := by
    rw [hsum, mul_one] at hint
    exact hint.trans (by gcongr; exact le_max_left _ _)
  have hcont := (S.isSectionSpace k).continuous_norm hs
  have hsup : ∀ z, ‖s z‖ ≤ M := by
    intro z
    refine Real.le_sqrt_of_sq_le ?_
    have h := hsub k hk s hs z 1 one_pos le_rfl
    simp only [Real.rpow_two, div_one] at h
    rw [pow_mul, Real.sq_sqrt hk0.le] at h
    have hle : ∫ x in ball z (1 / √k), ‖s x‖ ^ 2 ∂V ≤ C' / (k : ℝ) ^ n :=
      (setIntegral_le_integral ((hcont.pow 2).integrable_of_hasCompactSupport
        (.of_compactSpace _)) (ae_of_all _ fun x ↦ sq_nonneg _)).trans hint'
    refine h.trans ((mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_)
    have : (k : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  have h := hlip k hk s hs M hsup a b
  rw [hval a ha, hval b hb, ite_eq_left rfl, ite_eq_right hab.symm] at h
  simp only [norm_one, norm_zero, sub_zero, abs_one] at h
  have hsq : 0 < √(k : ℝ) := by positivity
  refine (div_le_div_of_nonneg_right (min_le_right _ _) hsq.le).trans ?_
  rw [div_le_iff₀ hsq, inv_le_iff_one_le_mul₀ (by positivity)]
  linarith

/-- Lemma 2 applied to the kernel at a level `j` below the level `k` of separation. -/
private lemma exists_sum_norm_kernel_sq_le (hS : S.IsRegular V n) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j → ∀ k ≥ j, ∀ Λ : Finset X, IsSeparatedAt δ k Λ → ∀ x,
      ∑ a ∈ Λ, ‖kernel V (S.H j) a x‖ ^ 2 ≤
        C * (k : ℝ) ^ n / δ ^ (2 * n) * ‖kernel V (S.H j) x x‖ := by
  obtain ⟨CP, hCP, hPP⟩ := hS.sum_le (p := 2) one_le_two
  refine ⟨CP, hCP, fun j hj1 k hjk Λ hΛ x ↦ ?_⟩
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hj1.trans hjk
  set δ' := δ * √((j : ℝ) / k) with hδ'
  have hratio : √((j : ℝ) / k) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one hk0]
    exact_mod_cast hjk
  have hδ'0 : 0 < δ' := mul_pos hδ (Real.sqrt_pos.2 (div_pos hj0 hk0))
  have hsep : IsSeparatedAt δ' j Λ := by
    intro y hy z hz hyz
    refine le_of_eq_of_le ?_ (hΛ y hy z hz hyz)
    rw [hδ', Real.sqrt_div hj0.le]
    have : √(j : ℝ) ≠ 0 := by positivity
    field_simp
  have h := hPP j hj1 δ' hδ'0
    ((mul_le_mul hδ1 hratio (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul 1)) Λ hsep _
    (kernel_mem (V := V) (H := S.H j) x)
  simp only [Real.rpow_two] at h
  have hsym : ∀ y, ‖kernel V (S.H j) y x‖ = ‖kernel V (S.H j) x y‖ := fun y ↦ by
    rw [← conj_kernel (V := V) (H := S.H j) x y, RCLike.norm_conj]
  rw [integral_congr_ae (ae_of_all _ fun y ↦ by rw [hsym y]),
    integral_norm_kernel_sq (S.isSectionSpace j)] at h
  refine h.trans_eq ?_
  have hδ'n : δ' ^ (2 * n) = δ ^ (2 * n) * ((j : ℝ) ^ n / (k : ℝ) ^ n) := by
    rw [hδ', mul_pow, pow_mul √((j : ℝ) / k), Real.sq_sqrt (div_nonneg hj0.le hk0.le),
      div_pow]
  have hjn : (j : ℝ) ^ n ≠ 0 := by positivity
  have hkn : (k : ℝ) ^ n ≠ 0 := by positivity
  have hδn : δ ^ (2 * n) ≠ 0 := by positivity
  rw [hδ'n]
  field_simp

/-- The estimates (19) and (20) for `Q_a(x) = |Π_m(a, x) Π_{m'}(a, x)| / (Π_m(x, x) Π_{m'}(x, x))`,
where `m + m' = d`, `m = ⌊d/2⌋`, and `a` runs over a set separated at the level `k ≥ d`. -/
private lemma exists_bounds_kernel_quotient (hS : S.IsRegular V n) (hP : S.IsPositive V n β) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ k ≥ d, ∀ Λ : Finset X, IsSeparatedAt δ k Λ →
      (∀ x, 0 < ‖kernel V (S.H (d / 2)) x x‖ ∧ 0 < ‖kernel V (S.H (d - d / 2)) x x‖) ∧
      (∀ x, ∑ a ∈ Λ, ‖kernel V (S.H (d / 2)) a x‖ * ‖kernel V (S.H (d - d / 2)) a x‖ /
          (‖kernel V (S.H (d / 2)) x x‖ * ‖kernel V (S.H (d - d / 2)) x x‖) ≤
            C * (k / d : ℝ) ^ n) ∧
      ∀ a, ∫ x, ‖kernel V (S.H (d / 2)) a x‖ * ‖kernel V (S.H (d - d / 2)) a x‖ /
          (‖kernel V (S.H (d / 2)) x x‖ * ‖kernel V (S.H (d - d / 2)) x x‖) ∂V ≤
            C / (d : ℝ) ^ n := by
  obtain ⟨c, C, hc, hC, k₀, hk₀, hdiag⟩ := hP.diag
  obtain ⟨CP, hCP, hKS⟩ := exists_sum_norm_kernel_sq_le hS hδ hδ1
  set C₃ := max (CP * C / δ ^ (2 * n) * (9 ^ n / c ^ 2)) (C * (9 ^ n / c ^ 2))
  refine ⟨C₃, lt_max_of_lt_right (by positivity), 2 * k₀ + 1, by omega,
    fun d hd k hk Λ hΛ ↦ ?_⟩
  set m := d / 2
  set m' := d - m
  have hmk : k₀ ≤ m := by omega
  have hm'k : k₀ ≤ m' := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hthird : ∀ j : ℕ, d ≤ j * 3 → j ≤ d → (d : ℝ) / 3 ≤ j ∧ (j : ℝ) ≤ d := fun j h1 h2 ↦
    ⟨(div_le_iff₀ three_pos).2 (by exact_mod_cast h1), by exact_mod_cast h2⟩
  have hmd := hthird m (by omega) (by omega)
  have hm'd := hthird m' (by omega) (by omega)
  have hlow : ∀ j : ℕ, k₀ ≤ j → (d : ℝ) / 3 ≤ j → ∀ x,
      c * ((d : ℝ) / 3) ^ n ≤ ‖kernel V (S.H j) x x‖ := fun j hj hjd x ↦
    le_trans (by gcongr) (hdiag j hj x).1
  have hpos : ∀ x, 0 < ‖kernel V (S.H m) x x‖ ∧ 0 < ‖kernel V (S.H m') x x‖ := fun x ↦
    ⟨lt_of_lt_of_le (by positivity) (hlow m hmk hmd.1 x),
      lt_of_lt_of_le (by positivity) (hlow m' hm'k hm'd.1 x)⟩
  have hden : ∀ x, (c * ((d : ℝ) / 3) ^ n) ^ 2 ≤
      ‖kernel V (S.H m) x x‖ * ‖kernel V (S.H m') x x‖ := fun x ↦ by
    rw [sq]
    exact mul_le_mul (hlow m hmk hmd.1 x) (hlow m' hm'k hm'd.1 x) (by positivity) (norm_nonneg _)
  have hamgm : ∀ u v : ℝ, u * v ≤ (u ^ 2 + v ^ 2) / 2 := fun u v ↦ by
    linarith [two_mul_le_add_sq u v]
  have h9 : (9 : ℝ) ^ n = (3 ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  refine ⟨hpos, fun x ↦ ?_, fun a ↦ ?_⟩
  · have hsum : ∀ j : ℕ, k₀ ≤ j → j ≤ d → ∑ a ∈ Λ, ‖kernel V (S.H j) a x‖ ^ 2 ≤
        CP * C / δ ^ (2 * n) * ((k : ℝ) ^ n * (d : ℝ) ^ n) := fun j hj hjd ↦ by
      refine (hKS j (hk₀.trans hj) k (hjd.trans hk) Λ hΛ x).trans ?_
      calc CP * (k : ℝ) ^ n / δ ^ (2 * n) * ‖kernel V (S.H j) x x‖
          ≤ CP * (k : ℝ) ^ n / δ ^ (2 * n) * (C * (d : ℝ) ^ n) := by
            refine mul_le_mul_of_nonneg_left ((hdiag j hj x).2.trans ?_) (by positivity)
            gcongr
        _ = CP * C / δ ^ (2 * n) * ((k : ℝ) ^ n * (d : ℝ) ^ n) := by ring
    rw [← Finset.sum_div, div_le_iff₀ (mul_pos (hpos x).1 (hpos x).2)]
    have h1 : ∑ a ∈ Λ, ‖kernel V (S.H m) a x‖ * ‖kernel V (S.H m') a x‖ ≤
        CP * C / δ ^ (2 * n) * ((k : ℝ) ^ n * (d : ℝ) ^ n) := by
      refine (Finset.sum_le_sum fun a _ ↦ hamgm _ _).trans ?_
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      have e1 := hsum m hmk (by omega)
      have e2 := hsum m' hm'k (by omega)
      linarith
    refine h1.trans ?_
    calc CP * C / δ ^ (2 * n) * ((k : ℝ) ^ n * (d : ℝ) ^ n)
        = CP * C / δ ^ (2 * n) * (9 ^ n / c ^ 2) * (k / d : ℝ) ^ n *
            (c * ((d : ℝ) / 3) ^ n) ^ 2 := by
          have : (d : ℝ) ^ n ≠ 0 := by positivity
          rw [h9, div_pow, div_pow]
          field_simp
      _ ≤ _ := by
          gcongr
          · exact le_max_left _ _
          · exact hden x
  · have hint : ∀ j : ℕ, Integrable (fun x ↦ ‖kernel V (S.H j) a x‖ ^ 2) V := fun j ↦
      (((continuous_norm_kernel (S.isSectionSpace j)).comp
        (continuous_const.prodMk continuous_id)).pow 2).integrable_of_hasCompactSupport
          (.of_compactSpace _)
    have hsq : ∀ j : ℕ, k₀ ≤ j → j ≤ d → ∫ x, ‖kernel V (S.H j) a x‖ ^ 2 ∂V ≤
        C * (d : ℝ) ^ n := fun j hj hjd ↦ by
      rw [integral_norm_kernel_sq (S.isSectionSpace j)]
      refine (hdiag j hj a).2.trans ?_
      gcongr
    have hb : 0 < (c * ((d : ℝ) / 3) ^ n) ^ 2 := by positivity
    have h1 : ∫ x, ‖kernel V (S.H m) a x‖ * ‖kernel V (S.H m') a x‖ /
          (‖kernel V (S.H m) x x‖ * ‖kernel V (S.H m') x x‖) ∂V ≤
        ∫ x, (‖kernel V (S.H m) a x‖ ^ 2 + ‖kernel V (S.H m') a x‖ ^ 2) / 2 /
          (c * ((d : ℝ) / 3) ^ n) ^ 2 ∂V := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ by positivity)
        ((((hint m).add (hint m')).div_const _).div_const _) (ae_of_all _ fun x ↦ ?_)
      exact div_le_div₀ (by positivity) (hamgm _ _) hb (hden x)
    refine h1.trans ?_
    rw [integral_div, integral_div, integral_add (hint m) (hint m'), div_le_iff₀ hb]
    have e1 := hsq m hmk (by omega)
    have e2 := hsq m' hm'k (by omega)
    have h2 : C * (9 ^ n / c ^ 2) / (d : ℝ) ^ n * (c * ((d : ℝ) / 3) ^ n) ^ 2 =
        C * (d : ℝ) ^ n := by
      have : (d : ℝ) ^ n ≠ 0 := by positivity
      rw [h9, div_pow]
      field_simp
    have h3 : C * (9 ^ n / c ^ 2) / (d : ℝ) ^ n * (c * ((d : ℝ) / 3) ^ n) ^ 2 ≤
        C₃ / (d : ℝ) ^ n * (c * ((d : ℝ) / 3) ^ n) ^ 2 := by
      gcongr
      exact le_max_right _ _
    linarith

/-- **Proposition 1.** If `Λ` is sampling for the supremum norm at the level `k + d`, it is a
sampling set at the level `k`. -/
theorem isSamplingFor_of_sup (hS : S.IsRegular V n) (hP : S.IsPositive V n β) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ k ≥ d, ∀ Λ : Finset X,
      IsSeparatedAt δ k Λ → ∀ M : ℝ,
        (∀ s ∈ S.H (k + d), ∀ m : ℝ, 0 ≤ m → (∀ a ∈ Λ, ‖s a‖ ≤ m) → ∀ x, ‖s x‖ ≤ M * m) →
          IsSamplingFor V (S.H k) ((k : ℝ) ^ n) Λ A (C * M ^ 2 * (k / d : ℝ) ^ (2 * n)) := by
  obtain ⟨C₃, hC₃, d₀, hd₀, hQ⟩ := exists_bounds_kernel_quotient hS hP hδ hδ1
  obtain ⟨CP, hCP, hPP⟩ := hS.sum_le (p := 2) one_le_two
  refine ⟨δ ^ (2 * n) / CP, C₃ ^ 2, by positivity, by positivity, d₀, hd₀,
    fun d hd k hk Λ hΛ M hM s hs ↦ ?_⟩
  have hk1 : 1 ≤ k := (hd₀.trans hd).trans hk
  have : (0 : ℝ) < k := by exact_mod_cast hk1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd₀.trans hd
  obtain ⟨hpos, hsumQ, hintQ⟩ := hQ d hd k hk Λ hΛ
  have hsint : Integrable (fun x ↦ ‖s x‖ ^ 2) V :=
    (((S.isSectionSpace k).continuous_norm hs).pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  constructor
  · have h := hPP k hk1 δ hδ hδ1 Λ hΛ s hs
    simp only [Real.rpow_two] at h
    have hkn : (k : ℝ) ^ n ≠ 0 := by positivity
    have hδn : δ ^ (2 * n) ≠ 0 := by positivity
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    field_simp
  set m := d / 2
  set m' := d - m
  set Q : X → X → ℝ := fun a x ↦ ‖kernel V (S.H m) a x‖ * ‖kernel V (S.H m') a x‖ /
    (‖kernel V (S.H m) x x‖ * ‖kernel V (S.H m') x x‖) with hQdef
  have hQ0 : ∀ a x, 0 ≤ Q a x := fun a x ↦ by positivity
  have hpt : ∀ x, ‖s x‖ ^ 2 ≤ M ^ 2 * (C₃ * (k / d : ℝ) ^ n) * ∑ a ∈ Λ, ‖s a‖ ^ 2 * Q a x := by
    intro x
    have : 0 ≤ M := by
      have := hM 0 (zero_mem _) 1 zero_le_one (fun a _ ↦ by simp) x
      simpa using this
    set D : ℂ := kernel V (S.H m) x x * kernel V (S.H m') x x with hD
    have hDn : ‖D‖ = ‖kernel V (S.H m) x x‖ * ‖kernel V (S.H m') x x‖ := norm_mul _ _
    have hD0 : D ≠ 0 := by
      rw [← norm_pos_iff, hDn]
      exact mul_pos (hpos x).1 (hpos x).2
    set P : X → ℂ := D⁻¹ • (s * (fun y ↦ kernel V (S.H m) y x) * fun y ↦ kernel V (S.H m') y x)
      with hPdef
    have hPmem : P ∈ S.H (k + d) := by
      have hkd : k + m + m' = k + d := by omega
      rw [← hkd]
      exact Submodule.smul_mem _ _ (S.mul_mem _ _ _ (S.mul_mem _ _ _ hs _ (kernel_mem x)) _
        (kernel_mem x))
    have hPn : ∀ y, ‖P y‖ = ‖s y‖ * Q y x := fun y ↦ by
      simp only [hPdef, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, norm_mul, norm_inv, hDn, hQdef]
      ring
    have hPx : ‖P x‖ = ‖s x‖ := by
      have : P x = s x := by
        simp only [hPdef, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, mul_assoc, ← hD]
        rw [mul_left_comm, inv_mul_cancel₀ hD0, mul_one]
      rw [this]
    have h1 : ‖s x‖ ≤ M * ∑ a ∈ Λ, ‖s a‖ * Q a x := by
      rw [← hPx]
      refine hM P hPmem _ (Finset.sum_nonneg fun a _ ↦ mul_nonneg (norm_nonneg _) (hQ0 _ _))
        (fun a ha ↦ ?_) x
      rw [hPn]
      exact Finset.single_le_sum (f := fun a ↦ ‖s a‖ * Q a x)
        (fun b _ ↦ mul_nonneg (norm_nonneg _) (hQ0 _ _)) ha
    have h2 : (∑ a ∈ Λ, ‖s a‖ * Q a x) ^ 2 ≤
        (∑ a ∈ Λ, ‖s a‖ ^ 2 * Q a x) * ∑ a ∈ Λ, Q a x :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Λ
        (fun a _ ↦ mul_nonneg (sq_nonneg _) (hQ0 _ _)) (fun a _ ↦ hQ0 _ _)
        fun a _ ↦ le_of_eq (by ring)
    have h3 : 0 ≤ ∑ a ∈ Λ, ‖s a‖ ^ 2 * Q a x :=
      Finset.sum_nonneg fun a _ ↦ mul_nonneg (sq_nonneg _) (hQ0 _ _)
    calc ‖s x‖ ^ 2 ≤ (M * ∑ a ∈ Λ, ‖s a‖ * Q a x) ^ 2 := by gcongr
      _ = M ^ 2 * (∑ a ∈ Λ, ‖s a‖ * Q a x) ^ 2 := mul_pow _ _ _
      _ ≤ M ^ 2 * ((∑ a ∈ Λ, ‖s a‖ ^ 2 * Q a x) * (C₃ * (k / d : ℝ) ^ n)) := by
          gcongr
          exact h2.trans (mul_le_mul_of_nonneg_left (hsumQ x) h3)
      _ = _ := by ring
  have hQint : ∀ a, Integrable (Q a) V := fun a ↦ by
    have hc : ∀ j : ℕ, Continuous (fun x ↦ ‖kernel V (S.H j) a x‖) ∧
        Continuous (fun x ↦ ‖kernel V (S.H j) x x‖) := fun j ↦
      ⟨(continuous_norm_kernel (S.isSectionSpace j)).comp (continuous_const.prodMk continuous_id),
        (continuous_norm_kernel (S.isSectionSpace j)).comp (continuous_id.prodMk continuous_id)⟩
    exact (((hc m).1.mul (hc m').1).div ((hc m).2.mul (hc m').2) fun x ↦
      (mul_pos (hpos x).1 (hpos x).2).ne').integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsumint : Integrable (fun x ↦ ∑ a ∈ Λ, ‖s a‖ ^ 2 * Q a x) V :=
    integrable_finsetSum _ fun a _ ↦ (hQint a).const_mul _
  refine (integral_mono hsint (hsumint.const_mul _) hpt).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun a _ ↦ (hQint a).const_mul _]
  have h4 : ∑ a ∈ Λ, ∫ x, ‖s a‖ ^ 2 * Q a x ∂V ≤ C₃ / (d : ℝ) ^ n * ∑ a ∈ Λ, ‖s a‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [integral_const_mul, mul_comm (C₃ / _)]
    exact mul_le_mul_of_nonneg_left (hintQ a) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
  have hkn : (k : ℝ) ^ n ≠ 0 := by positivity
  have hdn : (d : ℝ) ^ n ≠ 0 := by positivity
  rw [two_mul, pow_add, div_pow]
  field_simp

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- **Proposition 2.** A family of sections that is almost a Lagrange family gives interpolation. -/
theorem isInterpolationFor_of_almost_lagrange [DecidableEq X] {H : Submodule ℂ (X → ℂ)}
    {K C : ℝ} (hK : 0 < K) (hC : 0 < C) {Λ : Finset X}
    {s : X → X → ℂ} (hs : ∀ a ∈ Λ, s a ∈ H)
    (h1 : ∀ a ∈ Λ, s a a = 1) (h2 : ∀ a ∈ Λ, ∑ b ∈ Λ.erase a, ‖s a b‖ ≤ 1 / 2)
    (h3 : ∀ b ∈ Λ, ∑ a ∈ Λ.erase b, ‖s a b‖ ≤ 1 / 2)
    (h4 : ∀ c : X → ℂ, ∫ x, ‖∑ a ∈ Λ, c a * s a x‖ ^ 2 ∂V ≤ C / K * ∑ a ∈ Λ, ‖c a‖ ^ 2) :
    IsInterpolationFor V H K Λ (4 * C) := by
  intro v
  set E : (Λ → ℂ) →ₗ[ℂ] (Λ → ℂ) :=
    Matrix.mulVecLin (Matrix.of fun b a : Λ ↦ s a b) with hE
  have happ : ∀ (c : Λ → ℂ) (b : Λ), E c b = ∑ a : Λ, c a * s a b := fun c b ↦ by
    simp only [hE, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_comm]
  -- Schur's test for `E - 1`
  have key : ∀ c : Λ → ℂ, ∑ a, ‖c a‖ ^ 2 ≤ 4 * ∑ b, ‖E c b‖ ^ 2 := by
    intro c
    have herase : ∀ (g : X → ℝ) (b : Λ), ∑ a ∈ Finset.univ.erase b, g a =
        ∑ a ∈ Λ.erase (b : X), g a := fun g b ↦ by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ b), Finset.sum_erase_eq_sub b.property,
        Finset.univ_eq_attach, Finset.sum_attach]
    have hrow : ∀ b : Λ, ∑ a ∈ Finset.univ.erase b, ‖s a b‖ ≤ 1 / 2 := fun b ↦ by
      rw [herase (fun a ↦ ‖s a b‖) b]
      exact h3 _ b.property
    have hcol : ∀ a : Λ, ∑ b ∈ Finset.univ.erase a, ‖s a b‖ ≤ 1 / 2 := fun a ↦ by
      rw [herase (fun b ↦ ‖s a b‖) a]
      exact h2 _ a.property
    set e : Λ → ℂ := fun b ↦ ∑ a ∈ Finset.univ.erase b, c a * s a b
    have hEe : ∀ b, E c b = c b + e b := fun b ↦ by
      rw [happ, ← Finset.add_sum_erase _ _ (Finset.mem_univ b), h1 _ b.property, mul_one]
    have hb : ∀ b : Λ, ‖e b‖ ^ 2 ≤
        1 / 2 * ∑ a ∈ Finset.univ.erase b, ‖c a‖ ^ 2 * ‖s a b‖ := fun b ↦ by
      have hcs : (∑ a ∈ Finset.univ.erase b, ‖c a‖ * ‖s a b‖) ^ 2 ≤
          (∑ a ∈ Finset.univ.erase b, ‖s a b‖) *
            ∑ a ∈ Finset.univ.erase b, ‖c a‖ ^ 2 * ‖s a b‖ :=
        Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun a _ ↦ norm_nonneg _)
          (fun a _ ↦ by positivity) fun a _ ↦ le_of_eq (by ring)
      have hn : ‖e b‖ ≤ ∑ a ∈ Finset.univ.erase b, ‖c a‖ * ‖s a b‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ ↦ norm_mul _ _)
      refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (hcs.trans ?_)
      exact mul_le_mul_of_nonneg_right (hrow b) (Finset.sum_nonneg fun a _ ↦ by positivity)
    have hE2 : ∑ b, ‖e b‖ ^ 2 ≤ 1 / 4 * ∑ a, ‖c a‖ ^ 2 := by
      refine (Finset.sum_le_sum fun b _ ↦ hb b).trans ?_
      rw [← Finset.mul_sum, Finset.sum_comm' (t' := Finset.univ)
        (s' := fun a : Λ ↦ Finset.univ.erase a) (fun b a ↦ by simp [eq_comm])]
      have : ∑ a : Λ, ∑ b ∈ Finset.univ.erase a, ‖c a‖ ^ 2 * ‖s a b‖ ≤
          ∑ a : Λ, ‖c a‖ ^ 2 * (1 / 2) := Finset.sum_le_sum fun a _ ↦ by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hcol a) (sq_nonneg _)
      rw [← Finset.sum_mul] at this
      linarith
    have hpt : ∀ b, ‖c b‖ ^ 2 ≤ 2 * ‖E c b‖ ^ 2 + 2 * ‖e b‖ ^ 2 := fun b ↦ by
      have hle : ‖c b‖ ≤ ‖E c b‖ + ‖e b‖ := by
        have : c b = E c b - e b := by rw [hEe]; ring
        conv_lhs => rw [this]
        exact norm_sub_le _ _
      refine (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans ?_
      linarith [add_sq_le (a := ‖E c b‖) (b := ‖e b‖)]
    have := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦ hpt b
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
    linarith
  have hinj : Function.Injective E := by
    refine (injective_iff_map_eq_zero E).2 fun c hc ↦ funext fun a ↦ ?_
    have := key c
    simp only [hc, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, mul_zero] at this
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ sq_nonneg ‖c a‖).1
      (le_antisymm this (Finset.sum_nonneg fun a _ ↦ sq_nonneg _)) a (Finset.mem_univ a)
    simpa using h0
  obtain ⟨c, hc⟩ := LinearMap.surjective_of_injective hinj fun b : Λ ↦ v b
  set c' : X → ℂ := fun a ↦ if h : a ∈ Λ then c ⟨a, h⟩ else 0 with hc'
  have hc'a : ∀ a : Λ, c' a = c a := fun a ↦ by simp [hc']
  refine ⟨∑ a ∈ Λ, c' a • s a, Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ _ (hs a ha),
    fun x hx ↦ ?_, ?_⟩
  · have := congrFun hc ⟨x, hx⟩
    rw [happ] at this
    rw [Finset.sum_apply, ← this, ← Finset.sum_coe_sort Λ]
    simp only [Pi.smul_apply, smul_eq_mul, hc'a]
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (h4 c').trans ?_
    have h5 : ∑ a ∈ Λ, ‖c' a‖ ^ 2 ≤ 4 * ∑ a ∈ Λ, ‖v a‖ ^ 2 := by
      rw [← Finset.sum_coe_sort Λ, ← Finset.sum_coe_sort Λ (fun a ↦ ‖v a‖ ^ 2)]
      have := key c
      rw [hc] at this
      simpa only [hc'a] using this
    refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq ?_
    ring

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- A real linear form on `ℂ^Λ` is `u ↦ Re ∑ a_b u_b`, and on the vectors
`r ζ (Π(x, b))_b`, `|ζ| ≤ 1`, it takes the value `r |∑ a_b Π(x, b)|`. -/
private lemma exists_coefficients_of_linear_form {H : Submodule ℂ (X → ℂ)} {Λ : Finset X}
    (r : ℝ) (f : (Λ → ℂ) →L[ℝ] ℝ) :
    ∃ a : X → ℂ, (∀ u : Λ → ℂ, f u = (∑ b : Λ, a b * u b).re) ∧
      ∀ x, ∃ g ∈ {u : Λ → ℂ | ∃ (x : X) (ζ : ℂ), ‖ζ‖ ≤ 1 ∧
          u = fun b : Λ ↦ (r : ℂ) * ζ * kernel V H x b},
        f g = r * ‖∑ b ∈ Λ, a b * kernel V H x b‖ := by
  classical
  set a : X → ℂ := fun x ↦ if hx : x ∈ Λ then
    (f (Pi.single ⟨x, hx⟩ 1) : ℂ) - (f (Pi.single ⟨x, hx⟩ Complex.I) : ℂ) * Complex.I else 0
    with ha
  have hf : ∀ u : Λ → ℂ, f u = (∑ b : Λ, a b * u b).re := by
    intro u
    conv_lhs => rw [← Finset.univ_sum_single u]
    rw [map_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hu : (Pi.single b (u b) : Λ → ℂ) =
        (u b).re • (Pi.single b (1 : ℂ) : Λ → ℂ) +
          (u b).im • (Pi.single b Complex.I : Λ → ℂ) := by
      rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
      simp only [Complex.real_smul, mul_one, Complex.re_add_im]
    rw [hu, map_add, map_smul, map_smul]
    simp only [ha, b.property, dite_eq_left, Subtype.coe_eta, smul_eq_mul, Complex.mul_re,
      Complex.sub_re,
      Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      Complex.sub_im]
    ring
  refine ⟨a, hf, fun x ↦ ?_⟩
  set w := ∑ b ∈ Λ, a b * kernel V H x b with hw
  obtain ⟨ζ, hζ, hζw⟩ : ∃ ζ : ℂ, ‖ζ‖ ≤ 1 ∧ ζ * w = ‖w‖ := by
    obtain ⟨ζ, hζ, h⟩ := RCLike.exists_norm_eq_mul_self w
    exact ⟨ζ, hζ.le, h.symm⟩
  refine ⟨_, ⟨x, ζ, hζ, rfl⟩, ?_⟩
  have : ∑ b : Λ, a b * ((r : ℂ) * ζ * kernel V H x b) = (r : ℂ) * (ζ * w) := by
    rw [hw, ← Finset.sum_coe_sort Λ, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hf, this, hζw, ← Complex.ofReal_mul, Complex.ofReal_re]

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- If the sections `Π(·, b)`, `b ∈ Λ`, are linearly independent, the convex hull of the vectors
`r ζ (Π(x, b))_b`, `|ζ| ≤ 1`, is a neighbourhood of `0`. -/
private lemma zero_mem_interior_convexHull_kernel {H : Submodule ℂ (X → ℂ)} {Λ : Finset X}
    [Nonempty X] [Nonempty Λ] {r : ℝ} (hr0 : 0 < r)
    (hind : ∀ a : X → ℂ, (∀ x, ‖∑ b ∈ Λ, a b * kernel V H x b‖ ≤ 0) → ∀ b ∈ Λ, a b = 0) :
    (0 : Λ → ℂ) ∈ interior (convexHull ℝ {u : Λ → ℂ | ∃ (x : X) (ζ : ℂ), ‖ζ‖ ≤ 1 ∧
      u = fun b : Λ ↦ (r : ℂ) * ζ * kernel V H x b}) := by
  classical
  set G : Set (Λ → ℂ) := {u | ∃ (x : X) (ζ : ℂ), ‖ζ‖ ≤ 1 ∧
    u = fun b : Λ ↦ (r : ℂ) * ζ * kernel V H x b}
  set Q := convexHull ℝ G with hQ
  have hQc : Convex ℝ Q := convex_convexHull ℝ G
  have hneg : ∀ u ∈ Q, -u ∈ Q := by
    have hGneg : -G = G := by
      have : ∀ u ∈ G, -u ∈ G := by
        rintro u ⟨x, ζ, hζ, rfl⟩
        refine ⟨x, -ζ, by rwa [norm_neg], funext fun b ↦ ?_⟩
        rw [Pi.neg_apply, mul_neg, neg_mul]
      exact Subset.antisymm (fun u hu ↦ neg_neg u ▸ this _ hu) fun u hu ↦ this u hu
    intro u hu
    rw [hQ, ← hGneg, convexHull_neg]
    exact Set.neg_mem_neg.2 hu
  have h0G : (0 : Λ → ℂ) ∈ G :=
    ⟨Classical.arbitrary X, 0, by simp, funext fun b ↦ by simp⟩
  have hint : (interior Q).Nonempty := by
    rw [hQc.interior_nonempty_iff_affineSpan_eq_top, hQ, affineSpan_convexHull,
      AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial,
      vectorSpan_eq_span_vsub_set_right ℝ h0G]
    have himg : (fun g : Λ → ℂ ↦ g -ᵥ 0) '' G = G := by simp
    rw [himg]
    by_contra hne
    obtain ⟨g, hg0, hgG⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    obtain ⟨a, hf, hgx⟩ := exists_coefficients_of_linear_form (V := V) (H := H) (Λ := Λ) r
      g.toContinuousLinearMap
    have hz : ∀ x, ‖∑ b ∈ Λ, a b * kernel V H x b‖ ≤ 0 := fun x ↦ by
      obtain ⟨u, huG, hu⟩ := hgx x
      have h0 : g u = 0 := hgG (Submodule.subset_span huG)
      rw [LinearMap.coe_toContinuousLinearMap', h0] at hu
      exact le_of_eq ((mul_eq_zero.1 hu.symm).resolve_left hr0.ne')
    refine hg0 (LinearMap.ext fun u ↦ ?_)
    have := hf u
    rw [LinearMap.coe_toContinuousLinearMap'] at this
    rw [this, LinearMap.zero_apply, Finset.sum_eq_zero, Complex.zero_re]
    intro b _
    rw [hind a hz b b.property, zero_mul]
  obtain ⟨y, hy⟩ := hint
  have hsub : -interior Q ⊆ Q := fun u hu ↦ by
    simpa only [neg_neg] using hneg _ (interior_subset hu)
  have hny : -y ∈ interior Q :=
    interior_maximal hsub isOpen_interior.neg (Set.neg_mem_neg.2 hy)
  have := hQc.interior hy hny (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  rwa [smul_neg, add_neg_cancel] at this

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- The duality argument of Proposition 3: under the dual inequality, the unit vector at `b₀` is a
combination `∑ cᵢ (Π(xᵢ, b))_{b ∈ Λ}` with `∑ |cᵢ|` under control. -/
private lemma exists_representation_of_dual {H : Submodule ℂ (X → ℂ)} {Λ : Finset X} {M K : ℝ}
    (hM : 0 < M) (hK : 0 < K)
    (h : ∀ (a : X → ℂ) (m : ℝ), (∀ x, ‖∑ b ∈ Λ, a b * kernel V H x b‖ ≤ m * K) →
      ∀ b ∈ Λ, ‖a b‖ ≤ M * m) {b₀ : X} (hb₀ : b₀ ∈ Λ) [DecidableEq X] :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (x : ι → X), ∑ i, ‖c i‖ ≤ 2 * M / K ∧
      ∀ b ∈ Λ, ∑ i, c i * kernel V H (x i) b = if b = b₀ then 1 else 0 := by
  have : Nonempty X := ⟨b₀⟩
  have : Nonempty Λ := ⟨⟨b₀, hb₀⟩⟩
  set r := M / K with hr
  have hr0 : 0 < r := div_pos hM hK
  set G : Set (Λ → ℂ) := {u | ∃ (x : X) (ζ : ℂ), ‖ζ‖ ≤ 1 ∧
    u = fun b : Λ ↦ (r : ℂ) * ζ * kernel V H x b}
  set Q := convexHull ℝ G
  have hQc : Convex ℝ Q := convex_convexHull ℝ G
  have hform := fun f ↦ exists_coefficients_of_linear_form (V := V) (H := H) (Λ := Λ) r f
  set e : Λ → ℂ := Pi.single ⟨b₀, hb₀⟩ 1 with he
  have hcl : e ∈ closure Q := by
    by_contra hne
    obtain ⟨f, t, hft, hte⟩ := geometric_hahn_banach_closed_point hQc.closure isClosed_closure hne
    obtain ⟨a, hf, hg⟩ := hform f
    have hbound : ∀ x, ‖∑ b ∈ Λ, a b * kernel V H x b‖ ≤ t / M * K := fun x ↦ by
      obtain ⟨g, hgG, hfg⟩ := hg x
      have := (hft g (subset_closure (subset_convexHull ℝ G hgG))).le
      rw [hfg, hr] at this
      rw [div_mul_eq_mul_div, le_div_iff₀ hM]
      rw [div_mul_eq_mul_div, div_le_iff₀ hK] at this
      linarith
    have h1 := h a _ hbound b₀ hb₀
    rw [mul_div_cancel₀ _ hM.ne'] at h1
    have h2 : f e = (a b₀).re := by
      rw [hf, Finset.sum_eq_single ⟨b₀, hb₀⟩]
      · simp [he]
      · intro b _ hb
        simp [he, hb]
      · simp
    exact absurd (hte.trans_le (h2.le.trans ((Complex.re_le_norm _).trans h1))) (lt_irrefl _)
  have h0 : (0 : Λ → ℂ) ∈ interior Q :=
    zero_mem_interior_convexHull_kernel hr0 (fun a ha ↦ by
      have h1 := h a 0 (fun x ↦ (ha x).trans_eq (zero_mul _).symm)
      exact fun b hb ↦ by simpa using h1 b hb)
  have hhalf : (1 / 2 : ℝ) • e ∈ Q := by
    have := hQc.combo_interior_closure_subset_interior (a := 1 / 2) (b := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num) (Set.add_mem_add (Set.smul_mem_smul_set h0)
        (Set.smul_mem_smul_set hcl))
    rw [smul_zero, zero_add] at this
    exact interior_subset this
  obtain ⟨ι, _, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.1 hhalf
  choose x ζ hζ hzx using hz
  refine ⟨ι, inferInstance, fun i ↦ ((2 * r * w i : ℝ) : ℂ) * ζ i, x, ?_, fun b hb ↦ ?_⟩
  · calc ∑ i, ‖((2 * r * w i : ℝ) : ℂ) * ζ i‖ ≤ ∑ i, 2 * r * w i := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have : 0 ≤ 2 * r * w i := mul_nonneg (by positivity) (hw0 i)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg this]
          exact mul_le_of_le_one_right this (hζ i)
      _ = 2 * M / K := by rw [← Finset.mul_sum, hw1, hr, mul_one, mul_div_assoc]
  · have h1 := congrFun hsum ⟨b, hb⟩
    simp only [Finset.sum_apply, Pi.smul_apply, hzx, he, Complex.real_smul] at h1
    have h2 : ∑ i, ((2 * r * w i : ℝ) : ℂ) * ζ i * kernel V H (x i) b =
        2 * ∑ i, (w i : ℂ) * ((r : ℂ) * ζ i * kernel V H (x i) b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast
      ring
    rw [h2, h1, Pi.single_apply]
    by_cases hbb : b = b₀
    · simp [hbb]
    · simp [hbb]

/-- **Proposition 3**, the part that is used: the dual inequality gives Lagrange sections with a
bound of the `L¹` norm. -/
theorem exists_lagrange_of_dual (hV : VolumeBounds V (2 * n)) (hP : S.IsPositive V n β) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ Λ : Finset X, ∀ M : ℝ, 0 < M →
      (∀ (a : X → ℂ) (m : ℝ), (∀ x, ‖∑ b ∈ Λ, a b * kernel V (S.H k) x b‖ ≤ m * (k : ℝ) ^ n) →
        ∀ b ∈ Λ, ‖a b‖ ≤ M * m) →
      ∃ l : X → X → ℂ, (∀ a ∈ Λ, l a ∈ S.H k) ∧ (∀ a ∈ Λ, l a a = 1) ∧
        (∀ a ∈ Λ, ∀ b ∈ Λ, b ≠ a → l a b = 0) ∧
        ∀ a ∈ Λ, ∫ x, ‖l a x‖ ∂V ≤ C * M / (k : ℝ) ^ n := by
  classical
  obtain ⟨C₁, hC₁, k₁, hk₁, h14⟩ := integral_kernel_le hV hP
  refine ⟨2 * C₁, by positivity, k₁, hk₁, fun k hk Λ M hM h ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk₁.trans hk
  have hH := S.isSectionSpace k
  have hex : ∀ a ∈ Λ, ∃ l : X → ℂ, l ∈ S.H k ∧ (∀ b ∈ Λ, l b = if b = a then 1 else 0) ∧
      ∫ x, ‖l x‖ ∂V ≤ 2 * C₁ * M / (k : ℝ) ^ n := by
    intro a ha
    obtain ⟨ι, _, c, x, hc, hrep⟩ :=
      exists_representation_of_dual hM (by positivity : (0 : ℝ) < (k : ℝ) ^ n) h ha
    set l : X → ℂ := ∑ i, conj (c i) • fun y ↦ kernel V (S.H k) y (x i) with hl
    have happ : ∀ y, l y = ∑ i, conj (c i) * kernel V (S.H k) y (x i) := fun y ↦ by
      simp only [hl, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hlmem : l ∈ S.H k :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (kernel_mem _)
    refine ⟨l, hlmem, fun b hb ↦ ?_, ?_⟩
    · have h1 : l b = conj (∑ i, c i * kernel V (S.H k) (x i) b) := by
        rw [happ, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, conj_kernel]
      rw [h1, hrep b hb]
      split_ifs <;> simp
    have hsym : ∀ y z, ‖kernel V (S.H k) y z‖ = ‖kernel V (S.H k) z y‖ := fun y z ↦ by
      rw [← conj_kernel (V := V) (H := S.H k) z y, RCLike.norm_conj]
    have hint : ∀ i, Integrable (fun y ↦ ‖c i‖ * ‖kernel V (S.H k) (x i) y‖) V := fun i ↦
      (((continuous_norm_kernel hH).comp (continuous_const.prodMk
        continuous_id)).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
    have hle : ∫ y, ‖l y‖ ∂V ≤ ∫ y, ∑ i, ‖c i‖ * ‖kernel V (S.H k) (x i) y‖ ∂V := by
      refine integral_mono ((hH.continuous_norm hlmem).integrable_of_hasCompactSupport
        (.of_compactSpace _)) (integrable_finsetSum _ fun i _ ↦ hint i) fun y ↦ ?_
      rw [happ]
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [norm_mul, RCLike.norm_conj, hsym]
    refine hle.trans ?_
    rw [integral_finsetSum _ fun i _ ↦ hint i]
    have h2 : ∑ i, ∫ y, ‖c i‖ * ‖kernel V (S.H k) (x i) y‖ ∂V ≤ (∑ i, ‖c i‖) * C₁ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h14 k hk (x i)) (norm_nonneg _)
    refine h2.trans ((mul_le_mul_of_nonneg_right hc hC₁.le).trans_eq ?_)
    ring
  choose! l hl hval hint using hex
  refine ⟨l, hl, fun a ha ↦ by rw [hval a ha a ha, ite_eq_left rfl],
    fun a ha b hb hab ↦ by rw [hval a ha b hb, ite_eq_right hab], hint⟩

/-- **Proposition 4.** `L¹` interpolation at the level `k - d` gives interpolation at the level
`k`. -/
theorem isInterpolationFor_of_L1 (hS : S.IsRegular V n) (hP : S.IsPositive V n β) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ k > d, ∀ Λ : Finset X, IsSeparatedAt δ k Λ →
      ∀ (l : X → X → ℂ) (M : ℝ), (∀ a ∈ Λ, l a ∈ S.H (k - d)) → (∀ a ∈ Λ, l a a = 1) →
        (∀ a ∈ Λ, ∀ b ∈ Λ, b ≠ a → l a b = 0) →
        (∀ a ∈ Λ, ∫ x, ‖l a x‖ ∂V ≤ M / ((k - d : ℕ) : ℝ) ^ n) →
          IsInterpolationFor V (S.H k) ((k : ℝ) ^ n) Λ (C * M ^ 2 * (k / d : ℝ) ^ (2 * n)) := by
  obtain ⟨C₁, hC₁, hsub⟩ := hS.submean 1 le_rfl
  obtain ⟨C₀, hC₀, d₀, hd₀, h6⟩ := isInterpolationFor_of_lagrange hS hP hδ hδ1
  refine ⟨C₀ * C₁ ^ 2, by positivity, d₀, hd₀, fun d hd k hk Λ hΛ l M hl h1 h0 hL ↦ ?_⟩
  have hbd : ∀ a ∈ Λ, ∀ x, ‖l a x‖ ≤ C₁ * M := by
    intro a ha x
    have hk1 : 1 ≤ k - d := by omega
    have hk0 : (0 : ℝ) < (k - d : ℕ) := by exact_mod_cast hk1
    have h := hsub (k - d) hk1 (l a) (hl a ha) x 1 one_pos le_rfl
    simp only [Real.rpow_one, div_one] at h
    rw [pow_mul, Real.sq_sqrt hk0.le] at h
    have hi : Integrable (fun y ↦ ‖l a y‖) V :=
      ((S.isSectionSpace _).continuous_norm (hl a ha)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hle := (setIntegral_le_integral (s := ball x (1 / √(k - d : ℕ))) hi
      (ae_of_all _ fun y ↦ norm_nonneg _)).trans (hL a ha)
    refine h.trans ((mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_)
    have : ((k - d : ℕ) : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  have := h6 d hd k hk Λ hΛ l (C₁ * M) hl h1 h0 hbd
  have e : C₀ * (C₁ * M) ^ 2 * (k / d : ℝ) ^ (2 * n) =
      C₀ * C₁ ^ 2 * M ^ 2 * (k / d : ℝ) ^ (2 * n) := by ring
  rwa [e] at this

variable {ν : Measure X}

/-- The ratio (2) in real terms, for the curvature measure. -/
private lemma densityRatio_eq (hP : S.IsPositive V n β) {ν : Measure X}
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n))
    (Λ : ℕ → Finset X) {k : ℕ} (hk : 1 ≤ k) (x : X) {r : ℝ} (hr : 0 < r) :
    0 < ν.real (ball x r) ∧ densityRatio n ν Λ k x r =
      ENNReal.ofReal (((Λ k : Set X) ∩ ball x r).ncard / ((k : ℝ) ^ n * ν.real (ball x r))) := by
  have hcrit : 0 < criticalDensity n := by
    unfold criticalDensity
    positivity
  have hβc : Continuous fun x ↦ β x / criticalDensity n := hP.continuous.div_const _
  have : IsFiniteMeasure ν := by
    rw [hν]
    exact isFiniteMeasure_withDensity_ofReal
      (hβc.integrable_of_hasCompactSupport (.of_compactSpace _)).hasFiniteIntegral
  have hpos : 0 < ν (ball x r) := by
    rw [hν, withDensity_apply _ measurableSet_ball,
      setLIntegral_pos_iff hβc.measurable.ennreal_ofReal]
    have : Function.support (fun x ↦ ENNReal.ofReal (β x / criticalDensity n)) = univ :=
      eq_univ_of_forall fun y ↦ (ENNReal.ofReal_pos.2 (div_pos (hP.pos y) hcrit)).ne'
    rw [this, univ_inter]
    exact measure_ball_pos V x hr
  have hreal : 0 < ν.real (ball x r) := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  refine ⟨hreal, ?_⟩
  have hk0 : (0 : ℝ) < (k : ℝ) ^ n := pow_pos (by exact_mod_cast hk) n
  have hfin : ((Λ k : Set X) ∩ ball x r).Finite := (Λ k).finite_toSet.inter_of_left _
  rw [densityRatio, ENNReal.ofReal_div_of_pos (mul_pos hk0 hreal), ENNReal.ofReal_mul hk0.le,
    ENNReal.ofReal_natCast, ofReal_measureReal, ← hfin.cast_ncard_eq,
    ENNReal.ofReal_pow (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
  norm_cast

/-- In the definitions of `lowerCount` and `upperCount` a large `R` forces a large level. -/
private lemma lt_of_le_mul_sqrt {R D : ℝ} {N k : ℕ} (hD : 0 ≤ D) (h1 : R ≤ D * √k)
    (h2 : D * √N + 1 ≤ R) : N < k := by
  have h3 := lt_of_mul_lt_mul_left (show D * √N < D * √k by linarith) hD
  exact_mod_cast (Real.sqrt_lt_sqrt_iff (Nat.cast_nonneg N)).1 h3

/-- The ratio (2) at the level `k` in terms of the normalisation at the level `k'`. -/
private lemma div_pow_mul_eq_shift {a b c m : ℝ} {n : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    c / (a ^ n * m) = (b / a) ^ n * (c / (b ^ n * m)) := by
  have : b ^ n ≠ 0 := pow_ne_zero _ hb
  have : a ^ n ≠ 0 := pow_ne_zero _ ha
  rw [div_pow]
  field_simp

/-- The level `k - ⌊ε k⌋` compared with `k`. -/
private lemma sub_floor_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {k : ℕ} (hk : 2 / ε ≤ k) :
    (1 - ε) * k ≤ ((k - ⌊ε * k⌋₊ : ℕ) : ℝ) ∧ ((k - ⌊ε * k⌋₊ : ℕ) : ℝ) / k ≤ 1 - ε / 2 := by
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have hfl : (⌊ε * k⌋₊ : ℝ) ≤ ε * k := Nat.floor_le (by positivity)
  have hflk : ⌊ε * k⌋₊ ≤ k := Nat.floor_le_of_le (by nlinarith)
  rw [Nat.cast_sub hflk]
  refine ⟨by linarith, ?_⟩
  rw [div_le_iff₀ hk0]
  have h1 := Nat.lt_floor_add_one (ε * k)
  rw [div_le_iff₀ hε] at hk
  nlinarith

/-- If the sets of a separated array are sampling at the higher levels `(1 + ε) k`, the lower
density is strictly greater than the critical one. -/
theorem lt_lowerDensity_of_sampling_shift (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n))
    (hS : S.IsRegular V n) (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n))
    {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ) {ε A B : ℝ} (hε : 0 < ε) {k₀ : ℕ}
    (h : ∀ k ≥ k₀, IsSamplingFor V (S.H (k + ⌊ε * k⌋₊)) ((k + ⌊ε * k⌋₊ : ℕ) ^ n : ℝ) (Λ k) A B) :
    ENNReal.ofReal (criticalDensity n) < lowerDensity n ν Λ := by
  obtain ⟨δ₀, hδ₀, hsep⟩ := hΛ
  set δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  obtain ⟨K, hK, k₁, hk₁, h38⟩ := density_sampling hn hV hS hP hν hδ (min_le_right _ _)
  have hcrit : 0 < criticalDensity n := by
    unfold criticalDensity
    positivity
  set crit := criticalDensity n
  set K' := K * max 1 B with hK'
  have hK'0 : 0 < K' := by positivity
  set R₁ := K' * (1 + ε / 2) / (crit * (ε / 4)) with hR₁
  set N : ℕ := max k₀ (max k₁ ⌈2 / ε⌉₊)
  set D := diam (univ : Set X)
  have hD0 : 0 ≤ D := diam_nonneg
  have hmain : ∀ R ≥ max R₁ (D * √N + 1),
      ENNReal.ofReal (crit * (1 + ε / 4)) ≤ lowerCount n ν Λ R := by
    intro R hR
    refine le_iInf fun x ↦ le_iInf fun k ↦ le_iInf fun r ↦ le_iInf fun hk ↦ le_iInf fun hRr ↦
      le_iInf fun hrD ↦ ?_
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hsk : 0 < √(k : ℝ) := by positivity
    have hR0 : 0 < R := lt_of_lt_of_le (by positivity) ((le_max_right _ _).trans hR)
    have hr0 : 0 < r := lt_of_lt_of_le (div_pos hR0 hsk) hRr
    have hNk : N < k := lt_of_le_mul_sqrt hD0 ((div_le_iff₀ hsk).1 (hRr.trans hrD))
      ((le_max_right R₁ _).trans hR)
    set k' := k + ⌊ε * k⌋₊ with hk'
    have hkk' : (k : ℝ) ≤ k' := by exact_mod_cast Nat.le_add_right _ _
    have hk'0 : (0 : ℝ) < k' := hk0.trans_le hkk'
    have hsk' : 0 < √(k' : ℝ) := by positivity
    have hk0k : k₀ ≤ k := (le_max_left _ _).trans hNk.le
    have hk1k : k₁ ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hNk.le
    have hεk : 2 / ε ≤ k := (Nat.le_ceil _).trans (by
      exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hNk.le)
    have hratio : 1 + ε / 2 ≤ (k' : ℝ) / k := by
      rw [le_div_iff₀ hk0]
      have h1 := Nat.lt_floor_add_one (ε * k)
      rw [div_le_iff₀ hε] at hεk
      have h2 : (k' : ℝ) = k + (⌊ε * k⌋₊ : ℝ) := by rw [hk', Nat.cast_add]
      nlinarith
    have hsep' : IsSeparatedAt δ k' (Λ k) := fun a ha b hb hab ↦ by
      refine le_trans ?_ (hsep k hk a ha b hb hab)
      gcongr
      exact min_le_left _ _
    set r' := r * √k' with hr'
    have hrr : r' / √k' = r := mul_div_cancel_right₀ _ hsk'.ne'
    have hRr' : R ≤ r' := by
      have h1 : R ≤ r * √k := (div_le_iff₀ hsk).1 hRr
      exact h1.trans (by rw [hr']; gcongr)
    have h38' := h38 k' (hk1k.trans (Nat.le_add_right _ _)) (Λ k) A B hsep'
      (by exact_mod_cast h k hk0k) x r' (hR0.trans_le hRr') (by rwa [hrr])
    rw [hrr, ← hK'] at h38'
    obtain ⟨_, heq⟩ := densityRatio_eq hP hν Λ hk x hr0
    rw [heq]
    refine ENNReal.ofReal_le_ofReal ?_
    set c : ℝ := (((Λ k : Set X) ∩ ball x r).ncard : ℝ)
    have hsplit : c / ((k : ℝ) ^ n * ν.real (ball x r)) =
        ((k' : ℝ) / k) ^ n * (c / ((k' : ℝ) ^ n * ν.real (ball x r))) :=
      div_pow_mul_eq_shift hk0.ne' hk'0.ne'
    have hR1 : K' / R ≤ crit * (ε / 4) / (1 + ε / 2) := by
      have h1 := (le_max_left R₁ (D * √N + 1)).trans hR
      rw [hR₁, div_le_iff₀ (by positivity)] at h1
      rw [div_le_div_iff₀ hR0 (by positivity)]
      linarith
    have hlow : crit - crit * (ε / 4) / (1 + ε / 2) ≤ crit - K' / r' :=
      sub_le_sub_left ((div_le_div_of_nonneg_left hK'0.le hR0 hRr').trans hR1) _
    have hlow0 : 0 ≤ crit - crit * (ε / 4) / (1 + ε / 2) := by
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hcrit hε]
    have hpow : 1 + ε / 2 ≤ ((k' : ℝ) / k) ^ n :=
      hratio.trans (le_self_pow₀ (le_trans (by linarith) hratio) (by omega))
    rw [hsplit]
    refine le_trans ?_ (mul_le_mul hpow (hlow.trans h38') hlow0 (by positivity))
    have : (1 + ε / 2) ≠ 0 := by positivity
    have e : (1 + ε / 2) * (crit - crit * (ε / 4) / (1 + ε / 2)) = crit * (1 + ε / 4) := by
      field_simp
      ring
    rw [e]
  refine lt_of_lt_of_le ?_ (le_liminf_of_le (by isBoundedDefault)
    (eventually_atTop.2 ⟨_, hmain⟩))
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith [mul_pos hcrit hε])

/-- If the sets of a separated array are interpolating at the lower levels `(1 - ε) k`, the upper
density is strictly smaller than the critical one. -/
theorem upperDensity_lt_of_interpolation_shift (hn : 1 ≤ n)
    (hV : VolumeBounds V (2 * n)) (hS : S.IsRegular V n) (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n))
    {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ) {ε C : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {k₀ : ℕ} (h : ∀ k ≥ k₀,
      IsInterpolationFor V (S.H (k - ⌊ε * k⌋₊)) ((k - ⌊ε * k⌋₊ : ℕ) ^ n : ℝ) (Λ k) C) :
    upperDensity n ν Λ < ENNReal.ofReal (criticalDensity n) := by
  obtain ⟨δ₀, hδ₀, hsep⟩ := hΛ
  have h1ε : 0 < 1 - ε := by linarith
  have hs1 : √(1 - ε) ≤ 1 := by
    rw [Real.sqrt_le_one]
    linarith
  have hs0 : 0 < √(1 - ε) := Real.sqrt_pos.2 h1ε
  set δ := min δ₀ 1 * √(1 - ε) with hδd
  have hδ : 0 < δ := mul_pos (lt_min hδ₀ one_pos) hs0
  have hδ1 : δ ≤ 1 := (mul_le_mul (min_le_right _ _) hs1 hs0.le zero_le_one).trans_eq (one_mul 1)
  obtain ⟨K, hK, k₁, hk₁, h39⟩ := density_interpolation hn hV hS hP hν hδ hδ1
  have hcrit : 0 < criticalDensity n := by
    unfold criticalDensity
    positivity
  set crit := criticalDensity n
  set K' := K * max 1 C with hK'
  have : 0 < K' := by positivity
  set R₁ := max (1 / √(1 - ε)) (K' / (crit * (ε / 4) * √(1 - ε)))
  set N : ℕ := max k₀ (max ⌈k₁ / (1 - ε)⌉₊ ⌈2 / ε⌉₊)
  set D := diam (univ : Set X)
  have hD0 : 0 ≤ D := diam_nonneg
  have hmain : ∀ R ≥ max R₁ (D * √N + 1),
      upperCount n ν Λ R ≤ ENNReal.ofReal (crit * (1 - ε / 4)) := by
    intro R hR
    refine iSup_le fun x ↦ iSup_le fun k ↦ iSup_le fun r ↦ iSup_le fun hk ↦ iSup_le fun hRr ↦
      iSup_le fun hrD ↦ ?_
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hsk : 0 < √(k : ℝ) := by positivity
    have hR0 : 0 < R := lt_of_lt_of_le (by positivity) ((le_max_right _ _).trans hR)
    have hr0 : 0 < r := lt_of_lt_of_le (div_pos hR0 hsk) hRr
    have hNk : N < k := lt_of_le_mul_sqrt hD0 ((div_le_iff₀ hsk).1 (hRr.trans hrD))
      ((le_max_right R₁ _).trans hR)
    set k' := k - ⌊ε * k⌋₊
    have hεk : 2 / ε ≤ k := (Nat.le_ceil _).trans (by
      exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hNk.le)
    obtain ⟨hk'low, hratio⟩ : (1 - ε) * k ≤ k' ∧ (k' : ℝ) / k ≤ 1 - ε / 2 :=
      sub_floor_bounds hε hε1 hεk
    have hk'0 : (0 : ℝ) < k' := lt_of_lt_of_le (mul_pos h1ε hk0) hk'low
    have hsk' : 0 < √(k' : ℝ) := by positivity
    have hk0k : k₀ ≤ k := (le_max_left _ _).trans hNk.le
    have hk1k : (k₁ : ℝ) / (1 - ε) ≤ k := (Nat.le_ceil _).trans (by
      exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hNk.le)
    have hk1k' : k₁ ≤ k' := by
      rw [div_le_iff₀ h1ε, mul_comm] at hk1k
      exact_mod_cast hk1k.trans hk'low
    have hsqrt : √(1 - ε) * √k ≤ √k' := by
      rw [← Real.sqrt_mul h1ε.le]
      exact Real.sqrt_le_sqrt hk'low
    have hsep' : IsSeparatedAt δ k' (Λ k) := fun a ha b hb hab ↦ by
      refine le_trans ?_ (hsep k hk a ha b hb hab)
      rw [div_le_div_iff₀ hsk' hsk, hδd, mul_assoc]
      exact mul_le_mul (min_le_left _ _) hsqrt (by positivity) hδ₀.le
    set r' := r * √k' with hr'
    have hrr : r' / √k' = r := mul_div_cancel_right₀ _ hsk'.ne'
    have hRr' : R * √(1 - ε) ≤ r' := by
      have h1 : R ≤ r * √k := (div_le_iff₀ hsk).1 hRr
      refine (mul_le_mul_of_nonneg_right h1 hs0.le).trans ?_
      rw [hr', mul_assoc, mul_comm √(k : ℝ)]
      exact mul_le_mul_of_nonneg_left hsqrt hr0.le
    have hRR : R₁ ≤ R := (le_max_left _ _).trans hR
    have hr'1 : 1 ≤ r' := by
      have h1 := (le_max_left _ _).trans hRR
      rw [div_le_iff₀ hs0] at h1
      exact h1.trans hRr'
    have h39' := h39 k' hk1k' (Λ k) C hsep' (by exact_mod_cast h k hk0k) x r' hr'1 (by rwa [hrr])
    rw [hrr, ← hK'] at h39'
    obtain ⟨hνpos, heq⟩ := densityRatio_eq hP hν Λ hk x hr0
    rw [heq]
    refine ENNReal.ofReal_le_ofReal ?_
    set c : ℝ := (((Λ k : Set X) ∩ ball x r).ncard : ℝ)
    have hsplit : c / ((k : ℝ) ^ n * ν.real (ball x r)) =
        ((k' : ℝ) / k) ^ n * (c / ((k' : ℝ) ^ n * ν.real (ball x r))) :=
      div_pow_mul_eq_shift hk0.ne' hk'0.ne'
    have hup : crit + K' / r' ≤ crit * (1 + ε / 4) := by
      have h1 := (le_max_right _ _).trans hRR
      rw [div_le_iff₀ (by positivity)] at h1
      have h2 : K' / r' ≤ crit * (ε / 4) := by
        rw [div_le_iff₀ (lt_of_lt_of_le one_pos hr'1)]
        refine h1.trans ?_
        have := mul_le_mul_of_nonneg_left hRr' (show 0 ≤ crit * (ε / 4) by positivity)
        linarith
      linarith
    have hpow : ((k' : ℝ) / k) ^ n ≤ 1 - ε / 2 :=
      (pow_le_of_le_one (by positivity) (hratio.trans (by linarith)) (by omega)).trans hratio
    rw [hsplit]
    refine (mul_le_mul hpow (h39'.trans hup) (by positivity) (by linarith)).trans ?_
    nlinarith [mul_pos hcrit (mul_pos hε hε)]
  refine lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault)
    (eventually_atTop.2 ⟨_, hmain⟩)) ?_
  exact (ENNReal.ofReal_lt_ofReal_iff hcrit).2 (by nlinarith [mul_pos hcrit hε])

end FM
