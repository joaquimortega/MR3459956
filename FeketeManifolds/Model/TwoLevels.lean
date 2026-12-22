/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Model.Limits
public import FeketeManifolds.Abstract.Decay
import all FeketeManifolds.Abstract.Decay

/-!
# One array in the scaled coordinates of two levels

In Section 9.2 the set `Λ k` is looked at in the coordinates of a level `k'` with `k' / k → 1`. In
these coordinates it is the set of the level `k`, dilated by `√k' / √k`. Some lemmas on separated
sets and on separated arrays that are used together with this.
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace FM

/-- A separated set has finitely many points in each ball. -/
theorem IsSep.finite_inter_closedBall {n : ℕ} {δ : ℝ} {Γ : Set (Cn n)} (h : IsSep δ Γ)
    (hδ : 0 < δ) (M : ℝ) : (Γ ∩ closedBall 0 M).Finite := by
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : Cn n) M) (half_pos hδ)
  have hy : ∀ a ∈ Γ ∩ closedBall 0 M, ∃ y ∈ t, a ∈ ball y (δ / 2) := fun a ha ↦ by
    simpa using hcov ha.2
  choose! f hf hfa using hy
  refine Set.Finite.of_finite_image (f := f) (ht.subset (image_subset_iff.2 hf)) ?_
  intro a ha b hb hab
  by_contra hne
  have h1 := hfa a ha
  have h2 := hfa b hb
  rw [mem_ball] at h1 h2
  rw [hab] at h1
  linarith [h a ha.1 b hb.1 hne, dist_triangle_right a b (f b)]

/-- The Gaussian is summable over a separated set. -/
theorem IsSep.summable_exp_neg_sq {n : ℕ} {δ : ℝ} {Γ : Set (Cn n)} (h : IsSep δ Γ) (hδ : 0 < δ) :
    Summable fun σ : Γ ↦ Real.exp (-‖(σ : Cn n)‖ ^ 2 / 4) := by
  obtain ⟨C, -, hC⟩ := exists_fockSum_le (n := n) (half_pos hδ)
  set g : Cn n → Cn n := fun σ ↦ (1 / 2 : ℝ) • σ with hg
  have hginj : Function.Injective g := smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have hsep : IsSep (δ / 2) (g '' Γ) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    have := h a ha b hb fun e ↦ hab (e ▸ rfl)
    rw [hg, dist_smul₀, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hfin : ∫⁻ z : Cn n, ENNReal.ofReal (‖(1 : ℂ)‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) ≠ ⊤ := by
    have hi : Integrable fun z : Cn n ↦ Real.exp (-‖z‖ ^ 2) := by
      have h1 := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Cn n) (b := 1)
        (by simp) 0 0).norm
      refine h1.congr (ae_of_all _ fun z ↦ ?_)
      simp [Complex.norm_exp, ← Complex.ofReal_pow]
    simp only [norm_one, one_pow, one_mul]
    exact hi.lintegral_lt_top.ne
  have hle := hC (fun _ ↦ 1) (g '' Γ) univ hsep isOpen_univ (differentiableOn_const _)
    fun a _ ↦ subset_univ _
  rw [setLIntegral_univ] at hle
  have htop := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hle
  rw [fockSum, tsum_image (fun z ↦ ENNReal.ofReal (‖(1 : ℂ)‖ ^ 2 * Real.exp (-‖z‖ ^ 2)))
    hginj.injOn] at htop
  refine (ENNReal.summable_toReal htop).congr fun σ ↦ ?_
  rw [ENNReal.toReal_ofReal (by positivity), norm_one, one_pow, one_mul, hg, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  ring

variable {X : Type*} [MetricSpace X]

/-- A set separated at the level `k` is separated at the level `k' ≥ k / 4`, with half the
constant. -/
theorem IsSeparatedAt.half {δ : ℝ} {k k' : ℕ} {Λ : Finset X} (h : IsSeparatedAt δ k Λ)
    (hδ : 0 ≤ δ) (hk : 0 < k) (hk' : (k : ℝ) ≤ 4 * k') : IsSeparatedAt (δ / 2) k' Λ := by
  intro a ha b hb hab
  refine le_trans ?_ (h a ha b hb hab)
  have h1 : (0 : ℝ) < √k := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have h2 : √(k : ℝ) ≤ 2 * √k' := by
    refine (Real.sqrt_le_sqrt hk').trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h3 : (0 : ℝ) < √k' := by linarith
  rw [div_le_div_iff₀ h3 h1]
  nlinarith

/-- The sum of the exponentials over a separated set is uniformly bounded. -/
theorem exists_sum_exp_le [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {V : Measure X}
    [IsFiniteMeasure V] {n : ℕ} (hV : VolumeBounds V (2 * n)) {a δ : ℝ} (ha : 0 < a)
    (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ Λ : Finset X, IsSeparatedAt δ k Λ →
      ∀ x, ∑ b ∈ Λ, Real.exp (-a * √k * dist x b) ≤ M := by
  rcases (diam_nonneg (s := (univ : Set X))).eq_or_lt with hD | hD
  · refine ⟨1, one_pos, 1, le_rfl, fun k _ Λ _ x ↦ ?_⟩
    have hsub : ∀ y z : X, y = z := fun y z ↦ dist_le_zero.1
      ((dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ y) (mem_univ z)).trans_eq hD.symm)
    have hcard : Λ.card ≤ 1 := Finset.card_le_one.2 fun y _ z _ ↦ hsub y z
    refine (Finset.sum_le_card_nsmul Λ _ 1 fun b _ ↦ ?_).trans (by
      simpa using (Nat.cast_le (α := ℝ)).2 hcard)
    rw [hsub x b, dist_self, mul_zero, Real.exp_zero]
  obtain ⟨M, hM, hint⟩ := exists_integral_exp_le (V := V) hV ha
  obtain ⟨c, hc, hball⟩ := hV.le_ball
  refine ⟨Real.exp (a * (δ / 2)) * M / (c * (δ / 2) ^ (2 * n)), by positivity,
    max 1 ⌈(δ / 2 / diam (univ : Set X)) ^ 2⌉₊, le_max_left _ _, fun k hk Λ hΛ x ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hsk : (0 : ℝ) < √k := Real.sqrt_pos.2 hk0
  set ρ := δ / 2 / √k with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρD : ρ ≤ diam (univ : Set X) := by
    have h1 : (δ / 2 / diam (univ : Set X)) ^ 2 ≤ k :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hk)
    have h2 := Real.le_sqrt_of_sq_le h1
    rw [div_le_iff₀ hD] at h2
    rw [hρ, div_le_iff₀ hsk]
    linarith
  set f : X → ℝ := fun y ↦ Real.exp (-a * √k * dist x y) with hf
  have hfi : Integrable f V := (Real.continuous_exp.comp (continuous_const.mul
    (continuous_const.dist continuous_id))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hdisj : (Λ : Set X).PairwiseDisjoint fun b ↦ ball b ρ := by
    intro y hy z hz hyz
    refine ball_disjoint_ball ?_
    have h1 := hΛ y hy z hz hyz
    have e : ρ + ρ = δ / √k := by rw [hρ]; ring
    linarith
  have hterm : ∀ b ∈ Λ, c * ρ ^ (2 * n) * f b ≤
      Real.exp (a * (δ / 2)) * ∫ y in ball b ρ, f y ∂V := by
    intro b _
    have h1 : ∀ y ∈ ball b ρ, Real.exp (-(a * (δ / 2))) * f b ≤ f y := by
      intro y hy
      rw [hf, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h2 : dist x y ≤ dist x b + ρ :=
        (dist_triangle x b y).trans (by rw [dist_comm b]; linarith [mem_ball.1 hy])
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_pos ha hsk).le
      have e : a * √k * ρ = a * (δ / 2) := by rw [hρ]; field_simp
      rw [mul_add, e] at h3
      linarith
    have h2 := setIntegral_ge_of_const_le_real (μ := V) measurableSet_ball (measure_ne_top _ _)
      h1 hfi.integrableOn
    have h3 := mul_le_mul_of_nonneg_left (hball b ρ hρ0.le hρD)
      (show 0 ≤ Real.exp (-(a * (δ / 2))) * f b by positivity)
    have h4 := mul_le_mul_of_nonneg_left (h3.trans h2) (Real.exp_nonneg (a * (δ / 2)))
    have e : Real.exp (a * (δ / 2)) * (Real.exp (-(a * (δ / 2))) * f b * (c * ρ ^ (2 * n))) =
        c * ρ ^ (2 * n) * f b := by
      rw [Real.exp_neg]
      field_simp
    rwa [e] at h4
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← integral_biUnion_finset Λ
    (fun _ _ ↦ measurableSet_ball) hdisj fun _ _ ↦ hfi.integrableOn] at hsum
  have hle : ∫ y in ⋃ b ∈ Λ, ball b ρ, f y ∂V ≤ M / (k : ℝ) ^ n :=
    (setIntegral_le_integral hfi (ae_of_all _ fun y ↦ (Real.exp_pos _).le)).trans (hint k hk1 x)
  have h5 := hsum.trans (mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _))
  have e : ρ ^ (2 * n) = (δ / 2) ^ (2 * n) / (k : ℝ) ^ n := by
    rw [hρ, div_pow, pow_mul √(k : ℝ), Real.sq_sqrt hk0.le]
  rw [e] at h5
  rw [le_div_iff₀ (by positivity)]
  have hkn : (0 : ℝ) < (k : ℝ) ^ n := by positivity
  refine le_of_mul_le_mul_right ?_ (inv_pos.2 hkn)
  refine le_trans (le_of_eq ?_) (h5.trans_eq ?_)
  · ring
  · ring

/-- The dilation factor between two levels tends to `1` if the ratio of the levels does. -/
theorem tendsto_sqrt_div_sqrt {ι : Type*} {l : Filter ι} {κ κ' : ι → ℕ}
    (h : Tendsto (fun i ↦ (κ' i : ℝ) / κ i) l (𝓝 1)) :
    Tendsto (fun i ↦ √(κ' i) / √(κ i)) l (𝓝 1) := by
  have h1 := h.sqrt
  rw [Real.sqrt_one] at h1
  exact h1.congr fun i ↦ Real.sqrt_div (Nat.cast_nonneg _) _

namespace LocalModel

variable [MeasurableSpace X] {S : SectionSystem X} {V : Measure X} {n : ℕ} {P : Set X}
  (𝓜 : LocalModel S V n P)

/-- The scaled charts of two levels differ by a dilation. -/
theorem T_smul_sqrt_div (x : X) {k k' : ℕ} (hk' : 1 ≤ k') (w : Cn n) :
    𝓜.T x k' ((√k' / √k) • w) = 𝓜.T x k w := by
  have : (√(k' : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hk')).ne'
  rw [T, T, smul_smul]
  congr 2
  field_simp

/-- A point of `pull` at the level `k`, dilated, is a point of `pull` at the level `k'`. -/
theorem smul_mem_pull {x : X} {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') {Λ : Set X} {w : Cn n}
    (hw : w ∈ 𝓜.pull x k Λ) : (√k' / √k) • w ∈ 𝓜.pull x k' Λ := by
  have : (0 : ℝ) < √k := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have : (0 : ℝ) < √k' := Real.sqrt_pos.2 (by exact_mod_cast hk')
  refine ⟨?_, by rw [𝓜.T_smul_sqrt_div x hk']; exact hw.2⟩
  have h3 := mem_ball_zero_iff.1 hw.1
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc √k' / √k * ‖w‖ < √k' / √k * (𝓜.r₀ * √k) := by gcongr
    _ = 𝓜.r₀ * √k' := by field_simp

/-- Points of a weak limit of the sets of the levels `κ i` are limits of points of the same sets
in the coordinates of the levels `κ' i`, if `√κ' / √κ → 1`. -/
theorem eventually_exists_mem_pull {ι : Type*} {l : Filter ι} {κ κ' : ι → ℕ} {x : ι → X}
    {Λ : ι → Set X} {Γ : Set (Cn n)} {δ : ℝ} (hδ : 0 < δ) (hκ : ∀ i, 1 ≤ κ i)
    (hκ' : ∀ i, 1 ≤ κ' i) (hc : Tendsto (fun i ↦ √(κ' i) / √(κ i)) l (𝓝 1)) (hΓ : IsSep δ Γ)
    (h : TendstoWeakly (fun i ↦ 𝓜.pull (x i) (κ i) (Λ i)) l Γ) {σ : Cn n} (hσ : σ ∈ Γ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ w ∈ 𝓜.pull (x i) (κ' i) (Λ i), dist w σ < ε := by
  have h1 := TendstoWeakly.eventually_exists hδ hΓ h hσ (half_pos hε)
  have h2 : Tendsto (fun i ↦ |√(κ' i) / √(κ i) - 1| * (‖σ‖ + ε)) l (𝓝 0) := by
    simpa using ((hc.sub_const 1).abs).mul_const (‖σ‖ + ε)
  filter_upwards [h1, h2.eventually_lt_const (half_pos hε)] with i ⟨a, ha, had⟩ hi
  refine ⟨_, 𝓜.smul_mem_pull (hκ i) (hκ' i) ha, ?_⟩
  have h3 : ‖a‖ ≤ ‖σ‖ + ε := by
    have := norm_le_norm_add_norm_sub' a σ
    rw [← dist_eq_norm] at this
    linarith
  have h4 : dist ((√(κ' i) / √(κ i)) • a) a ≤ |√(κ' i) / √(κ i) - 1| * (‖σ‖ + ε) := by
    rw [dist_eq_norm, show (√(κ' i) / √(κ i)) • a - a = (√(κ' i) / √(κ i) - 1) • a by
      rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
    gcongr
  linarith [dist_triangle ((√(κ' i) / √(κ i)) • a) a σ]

/-- Each point of the weak limit is followed by one point of the sets of the levels `κ' i`, and in a
bounded set there are no other points. -/
theorem exists_tracking {ι : Type*} {l : Filter ι} {κ κ' : ι → ℕ} {x : ι → X} {Λ : ι → Set X}
    {Γ : Set (Cn n)} {δ : ℝ} (hδ : 0 < δ) (hκ : ∀ i, 1 ≤ κ i) (hκ' : ∀ i, 1 ≤ κ' i)
    (hc : Tendsto (fun i ↦ √(κ' i) / √(κ i)) l (𝓝 1))
    (hsep : ∀ i, IsSep δ (𝓜.pull (x i) (κ i) (Λ i)))
    (hsep' : ∀ i, IsSep δ (𝓜.pull (x i) (κ' i) (Λ i))) (hΓ : IsSep δ Γ)
    (h : TendstoWeakly (fun i ↦ 𝓜.pull (x i) (κ i) (Λ i)) l Γ) :
    ∃ w : Cn n → ι → Cn n,
      (∀ σ ∈ Γ, Tendsto (w σ) l (𝓝 σ) ∧ ∀ᶠ i in l, w σ i ∈ 𝓜.pull (x i) (κ' i) (Λ i)) ∧
      ∀ R : ℝ, ∀ᶠ i in l, ∀ a ∈ 𝓜.pull (x i) (κ' i) (Λ i), ‖a‖ ≤ R →
        ∃ σ ∈ Γ, ‖σ‖ ≤ R + 2 ∧ a = w σ i := by
  classical
  set w : Cn n → ι → Cn n := fun σ i ↦
    if h : ∃ a ∈ 𝓜.pull (x i) (κ' i) (Λ i), dist a σ < δ / 2 then h.choose else 0 with hw
  have huniq : ∀ σ i, ∀ a ∈ 𝓜.pull (x i) (κ' i) (Λ i), dist a σ < δ / 2 → a = w σ i := by
    intro σ i a ha had
    have hex : ∃ a ∈ 𝓜.pull (x i) (κ' i) (Λ i), dist a σ < δ / 2 := ⟨a, ha, had⟩
    simp only [hw, dite_eq_left hex]
    by_contra hne
    have h1 := hsep' i a ha _ hex.choose_spec.1 hne
    linarith [dist_triangle_right a hex.choose σ, hex.choose_spec.2]
  refine ⟨w, fun σ hσ ↦ ?_, fun R ↦ ?_⟩
  · have hev : ∀ ε > 0, ∀ᶠ i in l, w σ i ∈ 𝓜.pull (x i) (κ' i) (Λ i) ∧ dist (w σ i) σ < ε := by
      intro ε hε
      filter_upwards [𝓜.eventually_exists_mem_pull hδ hκ hκ' hc hΓ h hσ
        (lt_min hε (half_pos hδ))] with i ⟨a, ha, had⟩
      rw [← huniq σ i a ha (had.trans_le (min_le_right _ _))]
      exact ⟨ha, had.trans_le (min_le_left _ _)⟩
    exact ⟨Metric.tendsto_nhds.2 fun ε hε ↦ (hev ε hε).mono fun i hi ↦ hi.2,
      (hev 1 one_pos).mono fun i hi ↦ hi.1⟩
  have h1 := TendstoWeakly.eventually_forall hδ (.of_forall hsep) h (|R| + 1)
    (lt_min (show 0 < δ / 4 by positivity) one_pos)
  have h2 : Tendsto (fun i ↦ |√(κ i) / √(κ' i) - 1| * |R|) l (𝓝 0) := by
    have := (hc.inv₀ one_ne_zero).congr fun i ↦ inv_div _ _
    rw [inv_one] at this
    simpa using ((this.sub_const 1).abs).mul_const |R|
  filter_upwards [h1, h2.eventually_lt_const (lt_min (show 0 < δ / 4 by positivity) one_pos)]
    with i hi h2i a ha haR
  set a' : Cn n := (√(κ i) / √(κ' i)) • a
  have ha' : a' ∈ 𝓜.pull (x i) (κ i) (Λ i) := 𝓜.smul_mem_pull (hκ' i) (hκ i) ha
  have haa : dist a a' ≤ |√(κ i) / √(κ' i) - 1| * |R| := by
    rw [dist_comm, dist_eq_norm, show a' - a = (√(κ i) / √(κ' i) - 1) • a by
      rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
    gcongr
    exact haR.trans (le_abs_self R)
  have ha'n : ‖a'‖ ≤ |R| + 1 := by
    have h3 := norm_le_norm_add_norm_sub' a' a
    rw [← dist_eq_norm, dist_comm] at h3
    linarith [haR.trans (le_abs_self R), h2i.trans_le (min_le_right (δ / 4) 1)]
  obtain ⟨σ, hσ, hσd⟩ := hi a' ha' ha'n
  have hd : dist a σ < δ / 2 := by
    linarith [dist_triangle a a' σ, h2i.trans_le (min_le_left (δ / 4) 1),
      hσd.trans_le (min_le_left (δ / 4) 1)]
  refine ⟨σ, hσ, ?_, huniq σ i a ha hd⟩
  have h3 := norm_le_norm_add_norm_sub' σ a
  rw [← dist_eq_norm, dist_comm] at h3
  linarith [dist_triangle a a' σ, h2i.trans_le (min_le_right (δ / 4) 1),
    hσd.trans_le (min_le_right (δ / 4) 1)]

/-- The size of the frame in the scaled coordinates. -/
theorem exists_norm_fr {x : X} (hx : x ∈ P) {k : ℕ} (hk : 1 ≤ k) {w : Cn n}
    (hw : ‖w‖ < 𝓜.r₀ * √k) : ∃ ε : ℝ, |ε| ≤ 𝓜.C * ‖w‖ ^ 3 / √k ∧ |ε| ≤ ‖w‖ ^ 2 / 8 ∧
      ‖𝓜.fr x k w‖ = Real.exp (‖w‖ ^ 2 / 2 + ε) := by
  obtain ⟨ε, h1, h2, h3⟩ := 𝓜.norm_loc hx hk hw fun _ ↦ 1
  exact ⟨ε, h1, h2, by simpa [loc] using h3⟩

/-- The frame is uniformly bounded on bounded sets. -/
theorem norm_fr_le {x : X} (hx : x ∈ P) {k : ℕ} (hk : 1 ≤ k) {w : Cn n}
    (hw : ‖w‖ < 𝓜.r₀ * √k) : ‖𝓜.fr x k w‖ ≤ Real.exp (‖w‖ ^ 2) := by
  obtain ⟨ε, -, h2, h3⟩ := 𝓜.exists_norm_fr hx hk hw
  rw [h3]
  refine Real.exp_le_exp.2 ?_
  linarith [le_abs_self ε, sq_nonneg ‖w‖]

/-- The size of the frame tends to `e^{|σ|² / 2}`. -/
theorem tendsto_norm_fr {ι : Type*} {l : Filter ι} {κ : ι → ℕ} {x : ι → X} {w : ι → Cn n}
    {σ : Cn n} (hx : ∀ i, x i ∈ P) (hκ1 : ∀ i, 1 ≤ κ i) (hκ : Tendsto κ l atTop)
    (hw : Tendsto w l (𝓝 σ)) :
    Tendsto (fun i ↦ ‖𝓜.fr (x i) (κ i) (w i)‖) l (𝓝 (Real.exp (‖σ‖ ^ 2 / 2))) := by
  have hsk : Tendsto (fun i ↦ √(κ i : ℝ)) l atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hκ)
  have hin : ∀ᶠ i in l, ‖w i‖ < 𝓜.r₀ * √(κ i) := by
    filter_upwards [hw.norm.eventually_lt_const (lt_add_one ‖σ‖),
      (hsk.const_mul_atTop 𝓜.r₀_pos).eventually_ge_atTop (‖σ‖ + 1)] with i h1 h2
    exact h1.trans_le h2
  have hex : ∀ᶠ i in l, ∃ ε : ℝ, |ε| ≤ 𝓜.C * ‖w i‖ ^ 3 / √(κ i) ∧
      ‖𝓜.fr (x i) (κ i) (w i)‖ = Real.exp (‖w i‖ ^ 2 / 2 + ε) := by
    filter_upwards [hin] with i hi
    obtain ⟨ε, h1, -, h3⟩ := 𝓜.exists_norm_fr (hx i) (hκ1 i) hi
    exact ⟨ε, h1, h3⟩
  set e : ι → ℝ := fun i ↦ Real.log ‖𝓜.fr (x i) (κ i) (w i)‖ - ‖w i‖ ^ 2 / 2 with he
  have he0 : Tendsto e l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun i ↦ 𝓜.C * ‖w i‖ ^ 3 / √(κ i)) ?_
      (((hw.norm.pow 3).const_mul 𝓜.C).div_atTop hsk)
    filter_upwards [hex] with i ⟨ε, h1, h2⟩
    simp only [he, h2, Real.log_exp, add_sub_cancel_left, Real.norm_eq_abs]
    exact h1
  have h1 := (((hw.norm.pow 2).div_const 2).add he0).rexp
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [hex] with i ⟨ε, _, h2⟩
  simp only [he, add_sub_cancel]
  rw [Real.exp_log (h2 ▸ Real.exp_pos _)]

/-- For `k` large, a point is in `T (ball 0 R)` or far from `T z`, at the scale `1 / √k`. -/
theorem exists_mem_image_or_le_dist (hx : ∀ x : X, x ∈ P) {M R : ℝ} :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ x : X, ∀ z : Cn n, ‖z‖ ≤ M → ‖z‖ < 𝓜.r₀ * √k → ∀ b : X,
      (∃ w : Cn n, ‖w‖ ≤ R ∧ ‖w‖ < 𝓜.r₀ * √k ∧ 𝓜.T x k w = b) ∨
        (R - M) / 𝓜.C ≤ √k * dist (𝓜.T x k z) b := by
  have hC : 0 < 𝓜.C := zero_lt_one.trans_le 𝓜.one_le_C
  have hr := 𝓜.r₀_pos
  set N := (𝓜.C * (|M| * 𝓜.C + |R|) / 𝓜.r₀) ^ 2
  refine ⟨max 1 ⌈N⌉₊, le_max_left _ _, fun k hk x z hzM hz b ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (le_max_left _ _).trans hk
  have hsk : (0 : ℝ) < √k := Real.sqrt_pos.2 hk0
  have hN : 𝓜.C * (|M| * 𝓜.C + |R|) ≤ √k * 𝓜.r₀ := by
    have h1 : N ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hk)
    have h2 := Real.le_sqrt_of_sq_le h1
    rwa [div_le_iff₀ hr] at h2
  have hzr : (√(k : ℝ))⁻¹ • z ∈ ball (0 : Cn n) 𝓜.r₀ := by
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hsk.le, inv_mul_eq_div,
      div_lt_iff₀ hsk]
    exact hz
  by_cases hb : dist x b < 𝓜.r₀ / 𝓜.C
  · obtain ⟨y, hy, hyb⟩ := 𝓜.surj x (hx x) b hb
    set w : Cn n := √(k : ℝ) • y
    have hwy : (√(k : ℝ))⁻¹ • w = y := inv_smul_smul₀ hsk.ne' y
    have hwn : ‖w‖ = √k * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hsk.le]
    have hwr : ‖w‖ < 𝓜.r₀ * √k := by
      rw [hwn, mul_comm]
      gcongr
      exact mem_ball_zero_iff.1 hy
    have hT : 𝓜.T x k w = b := by rw [T, hwy, hyb]
    rcases le_or_gt ‖w‖ R with h | h
    · exact Or.inl ⟨w, h, hwr, hT⟩
    refine Or.inr ?_
    have h1 := 𝓜.le_dist x (hx x) _ hzr y hy
    rw [hyb] at h1
    have h2 : ‖w‖ - ‖z‖ ≤ √k * dist ((√(k : ℝ))⁻¹ • z) y := by
      have e : √k * dist ((√(k : ℝ))⁻¹ • z) y = dist z w := by
        conv_rhs => rw [show z = √(k : ℝ) • ((√(k : ℝ))⁻¹ • z) from
          (smul_inv_smul₀ hsk.ne' z).symm]
        rw [dist_smul₀, Real.norm_of_nonneg hsk.le]
      rw [e, dist_comm, dist_eq_norm]
      exact norm_sub_norm_le _ _
    rw [div_le_iff₀ hC]
    have h3 := mul_le_mul_of_nonneg_left h1 hsk.le
    rw [T]
    linarith
  · refine Or.inr ?_
    have h1 := 𝓜.dist_le x (hx x) 0 (mem_ball_self hr) _ hzr
    rw [𝓜.T_zero x (hx x), dist_zero_left, norm_smul, norm_inv, Real.norm_of_nonneg hsk.le] at h1
    have h2 : √k * dist x (𝓜.T x k z) ≤ 𝓜.C * |M| := by
      rw [T]
      refine (mul_le_mul_of_nonneg_left h1 hsk.le).trans ?_
      have e : √k * (𝓜.C * ((√(k : ℝ))⁻¹ * ‖z‖)) = 𝓜.C * ‖z‖ := by field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (hzM.trans (le_abs_self M)) hC.le
    have h3 : |M| * 𝓜.C + |R| ≤ √k * (𝓜.r₀ / 𝓜.C) := by
      rw [← mul_div_assoc, le_div_iff₀ hC]
      linarith
    have h4 : √k * (𝓜.r₀ / 𝓜.C) ≤ √k * dist x (𝓜.T x k z) + √k * dist (𝓜.T x k z) b := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left ((not_lt.1 hb).trans (dist_triangle _ _ _)) hsk.le
    have h5 : (R - M) / 𝓜.C ≤ |R| := by
      rw [div_le_iff₀ hC]
      have h6 : R - M ≤ |R| := by
        linarith [le_abs_self R, (norm_nonneg z).trans hzM]
      exact h6.trans (le_mul_of_one_le_right (abs_nonneg _) 𝓜.one_le_C)
    linarith [mul_comm |M| 𝓜.C]

end LocalModel

end FM
