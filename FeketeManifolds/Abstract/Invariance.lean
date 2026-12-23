/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Defs

/-!
# Invariance of the density condition under a change of metric (Section 9.1)

The second metric is given by a second metric space `Y` and a bi-Lipschitz bijection `e : X ≃ Y`.

## Implementation notes

* The paper compares the functions `f̃_r` and `f_r` of Section 9.1. Here the two integrals of the
  inequality (47) over `B₂(y, R / √k)` are compared with the two counting and measure terms
  directly by Tonelli's theorem, and the error `η μ_k(B₂)` is kept as in the paper, `μ_k(B₂)` being
  bounded by the separation.
* The case `X = ∅` is vacuous; otherwise the hypotheses force `0 < m` and `0 < diam X`.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace FM

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Tonelli: the integral over `A` of the `ν`-measure of the balls. -/
private theorem setLIntegral_measure_ball (V ν : Measure X) [IsFiniteMeasure V]
    [IsFiniteMeasure ν] (A : Set X) (s : ℝ) :
    ∫⁻ z in A, ν (ball z s) ∂V = ∫⁻ w, V.restrict A (ball w s) ∂ν := by
  have hT : MeasurableSet {p : X × X | dist p.1 p.2 < s} :=
    (isOpen_lt continuous_dist continuous_const).measurableSet
  have h1 : ∀ z : X, Prod.mk z ⁻¹' {p : X × X | dist p.1 p.2 < s} = ball z s := fun z ↦ by
    ext w; simp [dist_comm]
  have h2 : ∀ w : X, (fun z ↦ (z, w)) ⁻¹' {p : X × X | dist p.1 p.2 < s} = ball w s := fun w ↦ by
    ext z; simp
  have h := (Measure.prod_apply (μ := V.restrict A) (ν := ν) hT).symm.trans
    (Measure.prod_apply_symm hT)
  simpa only [h1, h2] using h

omit [CompactSpace X] in
/-- The integral over `A` of the number of points of `Λ` in the balls. -/
private theorem setLIntegral_ncard_ball (V : Measure X) (A : Set X) (Λ : Finset X) (s : ℝ) :
    ∫⁻ z in A, ((Λ : Set X) ∩ ball z s).ncard ∂V = ∑ a ∈ Λ, V.restrict A (ball a s) := by
  classical
  have h : ∀ z : X, (((Λ : Set X) ∩ ball z s).ncard : ℝ≥0∞) =
      ∑ a ∈ Λ, (ball a s).indicator (fun _ ↦ (1 : ℝ≥0∞)) z := fun z ↦ by
    have h1 : (Λ : Set X) ∩ ball z s = (Λ.filter fun a ↦ z ∈ ball a s : Set X) := by
      ext a; simp [dist_comm]
    simp only [indicator_apply]
    rw [h1, ncard_coe_finset, Finset.sum_boole]
  simp only [h]
  rw [lintegral_finsetSum _ fun a _ ↦ measurable_const.indicator measurableSet_ball]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [lintegral_indicator_const measurableSet_ball, one_mul]

/-- The number of points of a separated set in a ball, by the disjointness of small balls. -/
private theorem ncard_mul_le_of_separated {V : Measure X} [IsFiniteMeasure V] {Λ : Finset X}
    {d v : ℝ} (hsep : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → d ≤ dist a b)
    (hv : ∀ a : X, v ≤ V.real (ball a (d / 2))) {T : Set X} {x : X} {t : ℝ}
    (hT : T ⊆ ball x t) :
    (((Λ : Set X) ∩ T).ncard : ℝ) * v ≤ V.real (ball x (t + d / 2)) := by
  classical
  set G := Λ.filter (· ∈ T) with hG
  have h1 : (Λ : Set X) ∩ T = (G : Set X) := by ext; simp [hG]
  have hdisj : (G : Set X).PairwiseDisjoint fun a ↦ ball a (d / 2) := fun a ha b hb hab ↦ by
    refine ball_disjoint_ball ?_
    have := hsep a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hab
    linarith
  rw [h1, ncard_coe_finset, ← nsmul_eq_mul]
  refine (Finset.card_nsmul_le_sum G _ v fun a _ ↦ hv a).trans ?_
  rw [← measureReal_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball]
  refine measureReal_mono (iUnion₂_subset fun a ha ↦ ball_subset_ball' ?_)
  have := mem_ball.1 (hT (Finset.mem_filter.1 ha).2)
  linarith

/-- The inequality (47) of the paper, integrated over `A` with Tonelli's theorem: here `Am` is
contained in the set of the centres of the balls inside `A`, and `Ap` contains the centres of the
balls that meet `A`. -/
private theorem mul_measureReal_le_mul_ncard {V ν : Measure X} [IsFiniteMeasure V]
    [IsFiniteMeasure ν] {Λ : Finset X} {a s vl vu : ℝ} (ha : 0 ≤ a) (hvl : 0 ≤ vl) (hvu : 0 ≤ vu)
    (h : ∀ x, a * ν.real (ball x s) ≤ ((Λ : Set X) ∩ ball x s).ncard)
    (hl : ∀ x, vl ≤ V.real (ball x s)) (hu : ∀ x, V.real (ball x s) ≤ vu)
    {A Am Ap : Set X} (hAm : MeasurableSet Am) (hm : ∀ w ∈ Am, ball w s ⊆ A)
    (hp : ∀ w, (ball w s ∩ A).Nonempty → w ∈ Ap) :
    a * (vl * ν.real Am) ≤ ((Λ : Set X) ∩ Ap).ncard * vu := by
  classical
  have h1 : ENNReal.ofReal a * ∫⁻ z in A, ν (ball z s) ∂V ≤
      ∫⁻ z in A, ((Λ : Set X) ∩ ball z s).ncard ∂V := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z ↦ ?_
    rw [← ofReal_measureReal (measure_ne_top ν _), ← ENNReal.ofReal_mul ha,
      ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (h z)
  have h2 : ENNReal.ofReal vl * ν Am ≤ ∫⁻ w, V.restrict A (ball w s) ∂ν := by
    rw [← setLIntegral_const]
    refine (setLIntegral_mono' hAm fun w hw ↦ ?_).trans (setLIntegral_le_lintegral _ _)
    rw [Measure.restrict_eq_self V (hm w hw), ← ofReal_measureReal (measure_ne_top V _)]
    exact ENNReal.ofReal_le_ofReal (hl w)
  have h3 : ∑ w ∈ Λ, V.restrict A (ball w s) ≤
      ((Λ : Set X) ∩ Ap).ncard * ENNReal.ofReal vu := by
    have h4 : (Λ : Set X) ∩ Ap = (Λ.filter (· ∈ Ap) : Set X) := by ext; simp
    rw [h4, ncard_coe_finset, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [Measure.restrict_apply measurableSet_ball]
    split_ifs with hw
    · refine (measure_mono inter_subset_left).trans ?_
      rw [← ofReal_measureReal (measure_ne_top V _)]
      exact ENNReal.ofReal_le_ofReal (hu w)
    · rw [not_nonempty_iff_eq_empty.1 (mt (hp w) hw), measure_empty]
  rw [setLIntegral_measure_ball, setLIntegral_ncard_ball] at h1
  have h5 := ((mul_le_mul_right h2 _).trans h1).trans h3
  rw [← ofReal_measureReal (measure_ne_top ν Am), ← ENNReal.ofReal_mul hvl,
    ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h5
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) hvu)).1 h5

omit [BorelSpace X] in
/-- The asymptotics of the volume of balls force the manifold to have positive diameter. -/
private theorem diam_univ_pos_of_ball [Nonempty X] {m : ℕ} (hm : m ≠ 0) {V : Measure X} {ω : ℝ}
    (hω : 0 < ω) (hball : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      ∀ x, |V.real (ball x r) - ω * r ^ m| ≤ ε * r ^ m) : 0 < diam (univ : Set X) := by
  refine diam_nonneg.lt_of_ne fun h ↦ ?_
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨r₀, hr₀, hb⟩ := hball (ω / 2) (by positivity)
  have huniv : ∀ r : ℝ, 0 < r → ball x r = univ := fun r hr ↦ eq_univ_of_forall fun y ↦
    mem_ball.2 <| ((dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _)
      (mem_univ _)).trans h.symm.le).trans_lt hr
  have h2 : ∀ r : ℝ, 0 < r → r < r₀ →
      ω / 2 * r ^ m ≤ V.real univ ∧ V.real univ ≤ 3 * ω / 2 * r ^ m := fun r hr hrr ↦ by
    have := abs_le.1 (hb r hr hrr x)
    rw [huniv r hr] at this
    constructor <;> linarith [this.1, this.2]
  set a := ω / 2 * (r₀ / 2) ^ m
  have ha0 : 0 < a := by positivity
  have h3 : a ≤ V.real univ := (h2 (r₀ / 2) (by positivity) (by linarith)).1
  set t := min (r₀ / 2) (min 1 (a / (3 * ω)))
  have ht0 : 0 < t := lt_min (by positivity) (lt_min one_pos (by positivity))
  have h4 := (h2 t ht0 ((min_le_left _ _).trans_lt (by linarith))).2
  have h5 : t ^ m ≤ a / (3 * ω) :=
    (pow_le_of_le_one ht0.le ((min_le_right _ _).trans (min_le_left _ _)) hm).trans
      ((min_le_right _ _).trans (min_le_right _ _))
  have h6 : 3 * ω / 2 * t ^ m ≤ a / 2 := by
    refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq ?_
    field_simp
  linarith

/-- `(t / √k) ^ m = t ^ m / kⁿ` for `m = 2n`. -/
private theorem div_sqrt_pow_eq {m n : ℕ} (hn : m = 2 * n) (t : ℝ) (k : ℕ) :
    (t / √k) ^ m = t ^ m / (k : ℝ) ^ n := by
  rw [hn, div_pow, pow_mul √(k : ℝ), Real.sq_sqrt (Nat.cast_nonneg k)]

omit [CompactSpace X] [BorelSpace X] in
/-- The lower bound of `ν` of the balls of the second metric. -/
private theorem le_pow_mul_measureReal_preimage_ball {Y : Type*} [MetricSpace Y] {m n k : ℕ}
    (hn : m = 2 * n) (hk : 1 ≤ k) {V ν : Measure X} [IsFiniteMeasure ν] {b : ℝ} (hb : 0 < b)
    (hVν : ∀ s, V s ≤ ENNReal.ofReal b * ν s) {e : X ≃ Y} {c : ℝ} (hc : 0 < c)
    (h1 : ∀ x y, dist (e x) (e y) ≤ c * dist x y) {cv : ℝ} (hcv : 0 < cv)
    (hle : ∀ x r, 0 ≤ r → r ≤ diam (univ : Set X) → cv * r ^ m ≤ V.real (ball x r))
    (y : Y) {ρ : ℝ} (hρ : 0 < ρ) (hρD : ρ / c / √k ≤ diam (univ : Set X)) :
    cv / (b * c ^ m) * ρ ^ m ≤ (k : ℝ) ^ n * ν.real (e ⁻¹' ball y (ρ / √k)) := by
  have hK : (0 : ℝ) < (k : ℝ) ^ n := pow_pos (by exact_mod_cast hk) n
  set A := e ⁻¹' ball y (ρ / √k)
  have hsub : ball (e.symm y) (ρ / c / √k) ⊆ A := fun w hw ↦ by
    refine mem_ball.2 ?_
    have h3 := h1 w (e.symm y)
    rw [e.apply_symm_apply] at h3
    refine h3.trans_lt ?_
    have h4 := mul_lt_mul_of_pos_left (mem_ball.1 hw) hc
    rwa [div_right_comm, mul_div_cancel₀ _ hc.ne'] at h4
  have h3 := hle (e.symm y) (ρ / c / √k) (by positivity) hρD
  rw [div_sqrt_pow_eq hn, div_pow] at h3
  have h4 : V.real A ≤ b * ν.real A := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top ν _)) (hVν A)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb.le] at this
  have : IsFiniteMeasure V := ⟨(hVν univ).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _))⟩
  have h5 := h3.trans ((measureReal_mono hsub).trans h4)
  rw [mul_div_assoc', div_le_iff₀ hK] at h5
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc cv * ρ ^ m = cv * (ρ ^ m / c ^ m) * c ^ m := by field_simp
    _ ≤ b * ν.real A * (k : ℝ) ^ n * c ^ m := by gcongr
    _ = (k : ℝ) ^ n * ν.real A * (b * c ^ m) := by ring

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
/-- The estimate of `ν` of the shell of width `2d / √k` in the second metric. -/
private theorem pow_mul_measureReal_shell_le {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {m n k : ℕ} (hm : m ≠ 0) (hn : m = 2 * n) (hk : 1 ≤ k) {ν : Measure X}
    [IsFiniteMeasure ν] {e : X → Y} (he : Measurable e) {Ch : ℝ}
    (hsh : ∀ y r t, 0 ≤ r → 0 < t →
      (ν.map e).real (ball y (r + t) \ ball y r) ≤ Ch * t * (r + t) ^ (m - 1))
    (y : Y) {d ρ η a : ℝ} (hd0 : 0 < d) (hρ : 2 * d ≤ ρ) (hη : 0 ≤ η)
    (hsmall : 2 * Ch * d ≤ η * a * ρ)
    (hlow : a * ρ ^ m ≤ (k : ℝ) ^ n * ν.real (e ⁻¹' ball y (ρ / √k))) :
    (k : ℝ) ^ n * ν.real (e ⁻¹' ball y (ρ / √k)) -
      (k : ℝ) ^ n * ν.real (e ⁻¹' ball y ((ρ - 2 * d) / √k)) ≤
        η * ((k : ℝ) ^ n * ν.real (e ⁻¹' ball y (ρ / √k))) := by
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hK : (0 : ℝ) < (k : ℝ) ^ n := pow_pos (by exact_mod_cast hk) n
  have hρ0 : 0 < ρ := by linarith
  have h3 := hsh y ((ρ - 2 * d) / √k) (2 * d / √k) (div_nonneg (by linarith) hsk.le)
    (by positivity)
  have h4 : (ρ - 2 * d) / √k + 2 * d / √k = ρ / √k := by rw [← add_div]; ring
  have h5 : ball y ((ρ - 2 * d) / √k) ⊆ ball y (ρ / √k) :=
    ball_subset_ball (div_le_div_of_nonneg_right (by linarith) hsk.le)
  rw [h4, measureReal_sdiff h5 measurableSet_ball, map_measureReal_apply he measurableSet_ball,
    map_measureReal_apply he measurableSet_ball] at h3
  have h6 : 2 * d / √k * (ρ / √k) ^ (m - 1) = 2 * d * ρ ^ (m - 1) / (k : ℝ) ^ n := by
    have : 2 * d / √k * (ρ / √k) ^ (m - 1) = 2 * d / ρ * (ρ / √k) ^ (m - 1 + 1) := by
      rw [pow_succ]; field_simp
    rw [this, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm), div_sqrt_pow_eq hn,
      ← pow_sub_one_mul hm ρ]
    field_simp
  rw [mul_assoc Ch, h6, mul_div_assoc', le_div_iff₀ hK] at h3
  have h7 : (k : ℝ) ^ n * ν.real (e ⁻¹' ball y (ρ / √k)) -
      (k : ℝ) ^ n * ν.real (e ⁻¹' ball y ((ρ - 2 * d) / √k)) ≤ Ch * (2 * d * ρ ^ (m - 1)) := by
    linear_combination h3
  calc _ ≤ Ch * (2 * d * ρ ^ (m - 1)) := h7
    _ = 2 * Ch * d * ρ ^ (m - 1) := by ring
    _ ≤ η * a * ρ * ρ ^ (m - 1) := by gcongr
    _ = η * (a * ρ ^ m) := by rw [← mul_pow_sub_one hm ρ]; ring
    _ ≤ _ := by gcongr

/-- The number of points of a separated set in a ball of the second metric. -/
private theorem ncard_preimage_ball_le {Y : Type*} [MetricSpace Y] {m n k : ℕ}
    (hn : m = 2 * n) (hk : 1 ≤ k) {V : Measure X} [IsFiniteMeasure V] {Λ : Finset X}
    {e : X ≃ Y} {c : ℝ} (hc : 0 < c) (h2 : ∀ x y, dist x y ≤ c * dist (e x) (e y)) {δ : ℝ}
    (hδ : 0 < δ) {Cv : ℝ} (hbl : ∀ x r, 0 ≤ r → V.real (ball x r) ≤ Cv * r ^ m)
    {w : ℝ} (hw : 0 < w) (hsep : ∀ x x', x ∈ Λ → x' ∈ Λ → x ≠ x' → δ / √k ≤ dist x x')
    (hv : ∀ x : X, w * (δ / 2 / √k) ^ m ≤ V.real (ball x (δ / 2 / √k)))
    (y : Y) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    (((Λ : Set X) ∩ e ⁻¹' ball y (ρ / √k)).ncard : ℝ) ≤
      Cv * (c + δ / 2) ^ m / (w * (δ / 2) ^ m) * ρ ^ m := by
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hK : (0 : ℝ) < (k : ℝ) ^ n := pow_pos (by exact_mod_cast hk) n
  have hT : e ⁻¹' ball y (ρ / √k) ⊆ ball (e.symm y) (c * ρ / √k) := fun z hz ↦ by
    refine mem_ball.2 ?_
    have h3 := h2 z (e.symm y)
    rw [e.apply_symm_apply] at h3
    refine h3.trans_lt ?_
    rw [mul_div_assoc]
    exact mul_lt_mul_of_pos_left (mem_ball.1 hz) hc
  have h3 := ncard_mul_le_of_separated (V := V) (Λ := Λ) (d := δ / √k)
    (v := w * (δ / 2 / √k) ^ m) (fun x hx x' hx' ↦ hsep x x' hx hx') (fun x ↦ by
      rw [show δ / √k / 2 = δ / 2 / √k by ring]; exact hv x) hT
  have h4 : c * ρ / √k + δ / √k / 2 ≤ (c + δ / 2) * ρ / √k := by
    rw [show δ / √k / 2 = δ / 2 / √k by ring, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hsk.le
    have := le_mul_of_one_le_right (show 0 ≤ δ / 2 by positivity) hρ
    linarith
  have h5 := h3.trans ((measureReal_mono (ball_subset_ball h4)).trans (hbl _ _ (by positivity)))
  rw [div_sqrt_pow_eq hn, div_sqrt_pow_eq hn, mul_pow (c + δ / 2), mul_div_assoc', mul_div_assoc',
    mul_div_assoc', div_le_div_iff_of_pos_right hK] at h5
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc Cv]
  exact h5

/-- The integrated inequality for the balls of the second metric: the centres of the balls of
radius `s` inside `e⁻¹ B(y, ρ)` and of those meeting it. -/
private theorem mul_measureReal_le_mul_ncard_preimage {Y : Type*} [MetricSpace Y]
    {V ν : Measure X} [IsFiniteMeasure V] [IsFiniteMeasure ν] {Λ : Finset X} {a s vl vu : ℝ}
    (ha : 0 ≤ a) (hvl : 0 ≤ vl) (hvu : 0 ≤ vu)
    (h : ∀ x, a * ν.real (ball x s) ≤ ((Λ : Set X) ∩ ball x s).ncard)
    (hl : ∀ x, vl ≤ V.real (ball x s)) (hu : ∀ x, V.real (ball x s) ≤ vu)
    {e : X → Y} (he : Continuous e) {c d : ℝ} (hc : 0 ≤ c)
    (h1 : ∀ x y, dist (e x) (e y) ≤ c * dist x y) (y : Y) {ρ : ℝ} (hd : c * s ≤ d) :
    a * (vl * ν.real (e ⁻¹' ball y (ρ - d))) ≤
      ((Λ : Set X) ∩ e ⁻¹' ball y (ρ + d)).ncard * vu := by
  have hdist : ∀ z w : X, dist z w < s → dist (e z) (e w) ≤ d := fun z w h ↦
    (h1 z w).trans ((mul_le_mul_of_nonneg_left h.le hc).trans hd)
  refine mul_measureReal_le_mul_ncard (A := e ⁻¹' ball y ρ) ha hvl hvu h hl hu
    (isOpen_ball.preimage he).measurableSet (fun w hw z hz ↦ ?_) fun w ⟨z, hzw, hzA⟩ ↦ ?_
  · refine mem_ball.2 ((dist_triangle (e z) (e w) y).trans_lt ?_)
    have := hdist z w (mem_ball.1 hz)
    have hw' : dist (e w) y < ρ - d := mem_ball.1 hw
    linarith
  · refine mem_ball.2 ((dist_triangle (e w) (e z) y).trans_lt ?_)
    have := hdist z w (mem_ball.1 hzw)
    rw [dist_comm] at this
    have hz' : dist (e z) y < ρ := mem_ball.1 hzA
    linarith

/-- The inequality (47) integrated, with the volumes `(1 ± η) w` of the balls cancelled. -/
private theorem mul_measureReal_preimage_le_ncard {Y : Type*} [MetricSpace Y]
    {V ν : Measure X} [IsFiniteMeasure V] [IsFiniteMeasure ν] {Λ : Finset X} {s K p w η c d : ℝ}
    (hp : 0 ≤ p) (hK : 0 ≤ K) (hw : 0 < w) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (h : ∀ x, p * (K * ν.real (ball x s)) ≤ ((Λ : Set X) ∩ ball x s).ncard)
    (hvol : ∀ x, (1 - η) * w ≤ V.real (ball x s) ∧ V.real (ball x s) ≤ (1 + η) * w)
    {e : X → Y} (he : Continuous e) (hc : 0 ≤ c)
    (h1 : ∀ x y, dist (e x) (e y) ≤ c * dist x y) (y : Y) {ρ : ℝ} (hd : c * s ≤ d) :
    p * (1 - η) * (K * ν.real (e ⁻¹' ball y (ρ - d))) ≤
      (1 + η) * ((Λ : Set X) ∩ e ⁻¹' ball y (ρ + d)).ncard := by
  have h1η : 0 ≤ 1 - η := by linarith
  have h3 := mul_measureReal_le_mul_ncard_preimage (V := V) (ν := ν) (Λ := Λ) (s := s)
    (a := p * K) (vl := (1 - η) * w) (vu := (1 + η) * w) (mul_nonneg hp hK)
    (mul_nonneg h1η hw.le) (mul_nonneg (by linarith) hw.le)
    (fun x ↦ by rw [mul_assoc]; exact h x) (fun x ↦ (hvol x).1) (fun x ↦ (hvol x).2) he hc h1 y
    (ρ := ρ) hd
  refine le_of_mul_le_mul_right ?_ hw
  linear_combination h3

/-- The choice of the small error `η`: here `Mm`, `Mp` are `kⁿ ν` of the inner and outer balls,
and `N` is the number of points. -/
private theorem le_of_error_bounds {q ε η N Mm Mp Cs a t : ℝ} (hqε : 0 ≤ q + ε) (ha : 0 < a)
    (hCs : 0 ≤ Cs) (hη : 0 ≤ η) (hη2 : η ≤ 1 / 2)
    (hηε : η * (2 * (q + ε) + Cs / a) ≤ ε / 2) (hMp : 0 ≤ Mp)
    (h47 : (q + ε) * (1 - η) * Mm ≤ (1 + η) * N) (hshell : Mp - Mm ≤ η * Mp)
    (hcount : N ≤ Cs * t) (hlow : a * t ≤ Mp) : (q + ε / 2) * Mp ≤ N := by
  have h4 : η * N ≤ η * (Cs / a * Mp) := by
    refine mul_le_mul_of_nonneg_left (hcount.trans ?_) hη
    rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_assoc, mul_comm t]
    gcongr
  have h5 : (q + ε) * (1 - η) * ((1 - η) * Mp) ≤ (q + ε) * (1 - η) * Mm :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hqε (by linarith))
  have h6 : (q + ε / 2) * Mp ≤ ((q + ε) * (1 - 2 * η) - η * (Cs / a)) * Mp :=
    mul_le_mul_of_nonneg_right (by linear_combination hηε) hMp
  have h7 : 0 ≤ (q + ε) * η ^ 2 * Mp := by positivity
  linear_combination h6 + h7 + h5 + h47 + h4

omit [CompactSpace X] [BorelSpace X] in
/-- The lower bound of the volume of balls excludes the dimension `0`. -/
private theorem ne_zero_of_le_ball [Nonempty X] {V : Measure X} {m : ℕ} {c : ℝ} (hc : 0 < c)
    (hle : ∀ x r, 0 ≤ r → r ≤ diam (univ : Set X) → c * r ^ m ≤ V.real (ball x r)) : m ≠ 0 := by
  intro h0
  have := hle (Classical.arbitrary X) 0 le_rfl diam_nonneg
  rw [ball_zero, measureReal_empty, h0, pow_zero, mul_one] at this
  exact hc.not_ge this

/-- For `k` large all the radii used in the proof are small. -/
private theorem eventually_small_radii (k₀ : ℕ) (a b d : ℝ) {D r₀ : ℝ} (hD : 0 < D)
    (hr₀ : 0 < r₀) :
    ∀ᶠ k : ℕ in atTop, k₀ ≤ k ∧ 1 ≤ k ∧ a / √k < D ∧ b / √k < r₀ ∧ d / √k < r₀ := by
  have h : ∀ t u : ℝ, 0 < u → ∀ᶠ k : ℕ in atTop, t / √k < u := fun t u hu ↦
    ((tendsto_const_nhds (x := t)).div_atTop (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop)).eventually (gt_mem_nhds hu)
  exact (eventually_ge_atTop k₀).and <| (eventually_ge_atTop 1).and <|
    (h _ _ hD).and <| (h _ _ hr₀).and (h _ _ hr₀)

/-- A two-sided bound of a number from an estimate of the error. -/
private theorem mem_Icc_of_abs_sub_le {v ω η t : ℝ} (h : |v - ω * t| ≤ η * ω * t) :
    (1 - η) * ω * t ≤ v ∧ v ≤ (1 + η) * ω * t := by
  have := abs_le.1 h
  constructor <;> linarith [this.1, this.2]

/-- The choice of the small error `η` and of the radius `R` in the proof of the invariance. -/
private theorem exists_error_radius {p ε a Cs Ch t : ℝ} (hp : 0 < p) (hε : 0 < ε) (ha : 0 < a)
    (hCs : 0 ≤ Cs) : ∃ η R : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ η * (2 * p + Cs / a) ≤ ε / 2 ∧
      t + 1 ≤ R ∧ 2 * Ch * t / (η * a) ≤ R := by
  set η := min (1 / 2) (ε / 2 / (2 * p + Cs / a))
  have h0 : 0 < 2 * p + Cs / a := by positivity
  refine ⟨η, max (t + 1) (2 * Ch * t / (η * a)), lt_min (by norm_num) (by positivity),
    min_le_left _ _, ?_, le_max_left _ _, le_max_right _ _⟩
  rw [← le_div_iff₀ h0]
  exact min_le_right _ _

/-- The invariance of (48) under a change of metric, in the form (49). The function `v` is the
volume of the Euclidean balls, and `ν` and `V` are comparable. -/
theorem density_condition_invariant {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {m : ℕ} {V ν : Measure X} [IsFiniteMeasure V] [IsFiniteMeasure ν]
    (hV : VolumeBounds V m)
    {ω : ℝ} (hω : 0 < ω) (hball : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      ∀ x, |V.real (ball x r) - ω * r ^ m| ≤ ε * r ^ m)
    {b : ℝ} (hb : 0 < b) (hVν : ∀ s, V s ≤ ENNReal.ofReal b * ν s) (e : X ≃ Y) {c : ℝ}
    (hc : 0 < c) (h1 : ∀ x y, dist (e x) (e y) ≤ c * dist x y)
    (h2 : ∀ x y, dist x y ≤ c * dist (e x) (e y))
    (hshell : ∃ C : ℝ, 0 < C ∧ ∀ y r t, 0 ≤ r → 0 < t →
      (ν.map e).real (ball y (r + t) \ ball y r) ≤ C * t * (r + t) ^ (m - 1))
    {n : ℕ} (hn : m = 2 * n) {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ) {q ε r : ℝ} (hq : 0 < q)
    (hε : 0 < ε) (hr : 0 < r) {k₀ : ℕ} (h : ∀ k ≥ k₀, ∀ x, (q + ε) * ((k : ℝ) ^ n *
      ν.real (ball x (r / √k))) ≤ ((Λ k : Set X) ∩ ball x (r / √k)).ncard) :
    ∃ (R : ℝ) (k₁ : ℕ), 0 < R ∧ ∀ k ≥ k₁, ∀ y, (q + ε / 2) * ((k : ℝ) ^ n *
      (ν.map e).real (ball y (R / √k))) ≤ (e '' (Λ k : Set X) ∩ ball y (R / √k)).ncard := by
  cases isEmpty_or_nonempty X
  · exact ⟨1, 0, one_pos, fun _ _ y ↦ isEmptyElim (e.symm y)⟩
  obtain ⟨cv, hcv, hle⟩ := hV.le_ball
  obtain ⟨Cv, hCv, hbl⟩ := hV.ball_le
  obtain ⟨Ch, -, hsh⟩ := hshell
  obtain ⟨δ₀, hδ₀, hsep⟩ := hΛ
  have hm : m ≠ 0 := ne_zero_of_le_ball hcv hle
  have hD := diam_univ_pos_of_ball hm hω hball
  set D := diam (univ : Set X)
  have hec : Continuous e := (LipschitzWith.of_dist_le' h1).continuous
  have hem : Measurable e := hec.measurable
  set δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  set a := cv / (b * c ^ m) with hadef
  have ha : 0 < a := by positivity
  set Cs := Cv * (c + δ / 2) ^ m / (ω / 2 * (δ / 2) ^ m) 
  have hCs : 0 < Cs := by positivity
  obtain ⟨η, R, hη, hη2, hηε, hR1, hR2⟩ :=
    exists_error_radius (Ch := Ch) (t := c * r) (add_pos hq hε) hε ha hCs.le
  set ρ := R + c * r with hρdef
  have hcr : 0 < c * r := mul_pos hc hr
  have hρ1 : 1 ≤ ρ := by linarith only [hR1, hcr, hρdef]
  have hρ0 : 0 < ρ := by linarith only [hρ1]
  obtain ⟨r₀, hr₀, hasym⟩ := hball (η * ω) (mul_pos hη hω)
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1
    (eventually_small_radii k₀ (ρ / c) r (δ / 2) hD hr₀)
  refine ⟨ρ, k₁, hρ0, fun k hk y ↦ ?_⟩
  obtain ⟨hk0, hk1, hkD, hkr, hkδ⟩ := hk₁ k hk
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk1)
  have hK : (0 : ℝ) < (k : ℝ) ^ n := pow_pos (by exact_mod_cast hk1) n
  set s := r / √k
  have hs : 0 < s := div_pos hr hsk
  set A := e ⁻¹' ball y (R / √k)
  set Am := e ⁻¹' ball y ((R - c * r) / √k)
  set Ap := e ⁻¹' ball y (ρ / √k)
  have hvol : ∀ t : ℝ, 0 < t → t < r₀ → ∀ x, (1 - η) * ω * t ^ m ≤ V.real (ball x t) ∧
      V.real (ball x t) ≤ (1 + η) * ω * t ^ m := fun t ht htr x ↦
    mem_Icc_of_abs_sub_le (hasym t ht htr x)
  -- (47) integrated over `A`
  have hmain : (q + ε) * (1 - η) * ((k : ℝ) ^ n * ν.real Am) ≤
      (1 + η) * ((Λ k : Set X) ∩ Ap).ncard := by
    have h3 := mul_measureReal_preimage_le_ncard (V := V) (ν := ν) (Λ := Λ k) (s := s)
      (K := (k : ℝ) ^ n) (p := q + ε) (w := ω * s ^ m) (η := η) (by positivity) hK.le
      (mul_pos hω (pow_pos hs m)) hη.le (by linarith only [hη2])
      (fun x ↦ h k hk0 x)
      (fun x ↦ by simpa only [mul_assoc] using hvol s hs hkr x) hec hc.le h1 y
      (ρ := R / √k) (d := c * r / √k) (le_of_eq (mul_div_assoc c r _).symm)
    rwa [← sub_div, ← add_div] at h3
  -- the lower bound of `ν` of the balls of `Y`
  have hlow : a * ρ ^ m ≤ (k : ℝ) ^ n * ν.real Ap := by
    rw [hadef]
    exact le_pow_mul_measureReal_preimage_ball hn hk1 hb hVν hc h1 hcv hle y hρ0 hkD.le
  -- the shell
  have hshl : (k : ℝ) ^ n * ν.real Ap - (k : ℝ) ^ n * ν.real Am ≤
      η * ((k : ℝ) ^ n * ν.real Ap) := by
    have h7 : 2 * Ch * (c * r) ≤ η * a * ρ := by
      have h8 : 2 * Ch * (c * r) / (η * a) ≤ ρ := hR2.trans (by linarith only [hcr, hρdef])
      rw [div_le_iff₀ (mul_pos hη ha)] at h8
      linarith only [h8]
    have h3 := pow_mul_measureReal_shell_le (ν := ν) hm hn hk1 hem hsh y (d := c * r)
      (ρ := ρ) hcr (by linarith only [hR1, hcr, hρdef]) hη.le h7 hlow
    rwa [show ρ - 2 * (c * r) = R - c * r by rw [hρdef]; ring] at h3
  -- the separation
  have hcount : (((Λ k : Set X) ∩ Ap).ncard : ℝ) ≤ Cs * ρ ^ m := by
    refine ncard_preimage_ball_le (V := V) hn hk1 hc h2 hδ hbl (by positivity)
      (fun x x' ↦ ?_) (fun x ↦ ?_) y hρ1
    · exact fun hx hx' hne ↦ le_trans (div_le_div_of_nonneg_right (min_le_left _ _) hsk.le)
        (hsep k hk1 x hx x' hx' hne)
    · refine le_trans ?_ (hvol _ (by positivity) hkδ x).1
      have : ω / 2 ≤ (1 - η) * ω := by
        have := mul_le_mul_of_nonneg_right hη2 hω.le
        linarith only [this]
      gcongr
  -- conclusion
  rw [← image_inter_preimage, ncard_image_of_injective _ e.injective,
    map_measureReal_apply hem measurableSet_ball]
  exact le_of_error_bounds (N := (((Λ k : Set X) ∩ Ap).ncard : ℝ))
    (Mm := (k : ℝ) ^ n * ν.real Am) (Cs := Cs) (a := a) (t := ρ ^ m) (η := η)
    (by positivity) ha hCs.le hη.le hη2 hηε (mul_nonneg hK.le measureReal_nonneg) hmain hshl
    hcount hlow

end FM
