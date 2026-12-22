/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Fock.OneVariable
public import FeketeManifolds.Model.Limits
import FeketeManifolds.Model.TwoLevels
public import FeketeManifolds.Model.OneDim.Density

/-!
# Dimension one: the density condition (47) gives sampling for the supremum norm

By contradiction: limits in scaled normal coordinates of normalized sections that are small on
`Λ k` are bounded functions of the Bargmann–Fock space that vanish on a set which is too dense.
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace FM

/-- A separated set has finitely many points in a ball with any centre. -/
private lemma finite_inter_ball {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {Γ : Set (Cn n)}
    (h : IsSep δ Γ) (z : Cn n) (R : ℝ) : (Γ ∩ closedBall z R).Finite :=
  (h.finite_inter_closedBall hδ (R + ‖z‖)).subset
    (inter_subset_inter_right _ (closedBall_subset_closedBall' (by rw [dist_zero_right])))

/-- A lower bound for the number of points in all the slightly larger balls holds in the ball. -/
private lemma le_ncard_closedBall {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {Γ : Set (Cn n)}
    (h : IsSep δ Γ) (z : Cn n) {R N : ℝ}
    (hN : ∀ R' > R, N ≤ ((Γ ∩ closedBall z R').ncard : ℝ)) :
    N ≤ ((Γ ∩ closedBall z R).ncard : ℝ) := by
  have hfin : ((Γ ∩ closedBall z (R + 1)) \ closedBall z R).Finite :=
    (finite_inter_ball hδ h z _).sdiff
  have h1 : ∀ᶠ R' in 𝓝 R, ∀ x ∈ (Γ ∩ closedBall z (R + 1)) \ closedBall z R, R' < dist x z := by
    refine hfin.eventually_all.2 fun x hx ↦ ?_
    exact eventually_lt_nhds (not_le.1 fun hle ↦ hx.2 (mem_closedBall.2 hle))
  obtain ⟨R', hR', hR'1⟩ := (((h1.and (eventually_lt_nhds (lt_add_one R))).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi R))).exists
  refine (hN R' hR'1).trans (Nat.cast_le.2 (ncard_le_ncard (fun x hx ↦ ⟨hx.1, ?_⟩)
    (finite_inter_ball hδ h z R)))
  by_contra hxR
  have hx' : x ∈ closedBall z (R + 1) := closedBall_subset_closedBall hR'.2.le hx.2
  exact (hR'.1 x ⟨⟨hx.1, hx'⟩, hxR⟩).not_ge (mem_closedBall.1 hx.2)

/-- Points of separated sets with a weak limit `Γ₀` are counted by `Γ₀`. -/
private lemma eventually_ncard_le {ι : Type*} {l : Filter ι} {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {Γ : ι → Set (Cn n)} {Γ₀ : Set (Cn n)} (hΓ : ∀ᶠ i in l, IsSep δ (Γ i))
    (h0 : IsSep δ Γ₀) (h : TendstoWeakly Γ l Γ₀) (z : Cn n) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, (Γ i ∩ closedBall z R).ncard ≤ (Γ₀ ∩ closedBall z (R + ε)).ncard := by
  set e := min ε (δ / 3)
  have he0 : 0 < e := lt_min hε (by positivity)
  filter_upwards [hΓ, h.eventually_forall hδ hΓ (‖z‖ + R) he0] with i hi hclose
  have hex : ∀ b ∈ Γ i ∩ closedBall z R, ∃ σ ∈ Γ₀, dist b σ < e := fun b hb ↦ by
    refine hclose b hb.1 ?_
    have h1 := norm_le_norm_add_norm_sub' b z
    have h2 := mem_closedBall.1 hb.2
    rw [dist_eq_norm] at h2
    linarith
  choose! φ hφ hd using hex
  refine ncard_le_ncard_of_injOn φ (fun b hb ↦ ⟨hφ b hb, ?_⟩) (fun b hb b' hb' hbb ↦ ?_)
    (finite_inter_ball hδ h0 z _)
  · have h1 := dist_triangle_left (φ b) z b
    have h2 := mem_closedBall.1 hb.2
    have h3 := (hd b hb).trans_le (min_le_left _ _)
    rw [mem_closedBall]
    linarith
  · by_contra hne
    have h1 := hi b hb.1 b' hb'.1 hne
    have h2 := dist_triangle_right b b' (φ b)
    have h3 := (hd b hb).trans_le (min_le_right _ _)
    have h4 := (hd b' hb').trans_le (min_le_right _ _)
    rw [← hbb] at h4
    linarith

namespace LocalModel

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure] {S : SectionSystem X}
  {a : X → ℝ}

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- The limit of sections that are small on `Λ` vanishes on the weak limit of the sets `Σ`. -/
private lemma eq_zero_of_mem_limit (𝓜 : LocalModel S V 1 univ) {Λ : ℕ → Finset X}
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {κ κ' : ℕ → ℕ} {y : ℕ → X} {s : ℕ → X → ℂ}
    (hκ : ∀ j, j + 1 ≤ κ j) (hκ' : ∀ j, 1 ≤ κ' j)
    (ht : Tendsto (fun j ↦ √((κ' j : ℝ) / κ j)) l (𝓝 1)) (hκt : Tendsto κ' l atTop)
    (hsmall : ∀ j, ∀ p ∈ Λ (κ j), ‖s j p‖ ≤ 1 / (j + 1))
    {f : Cn 1 → ℂ} (hf : Differentiable ℂ f)
    (hlim : ∀ M : ℝ, TendstoUniformlyOn (fun j ↦ 𝓜.loc (y j) (κ' j) (s j)) f l (closedBall 0 M))
    {Γ₀ : Set (Cn 1)} {δ : ℝ} (hδ : 0 < δ) (h0 : IsSep δ Γ₀)
    (hw : TendstoWeakly (fun j ↦ 𝓜.pull (y j) (κ j) (Λ (κ j))) l Γ₀) {σ : Cn 1} (hσ : σ ∈ Γ₀) :
    f σ = 0 := by
  have : ∀ j, 1 ≤ κ j := fun j ↦ (Nat.le_add_left 1 j).trans (hκ j)
  have hmin : ∀ j, ∃ b : Cn 1, (𝓜.pull (y j) (κ j) (Λ (κ j))).Nonempty →
      b ∈ 𝓜.pull (y j) (κ j) (Λ (κ j)) ∧
        ∀ b' ∈ 𝓜.pull (y j) (κ j) (Λ (κ j)), dist b σ ≤ dist b' σ := fun j ↦ by
    by_cases hne : (𝓜.pull (y j) (κ j) (Λ (κ j))).Nonempty
    · obtain ⟨b, hb, h⟩ := exists_min_image _ (fun b ↦ dist b σ)
        (𝓜.finite_pull (mem_univ (y j)) (κ j) (Λ (κ j))) hne
      exact ⟨b, fun _ ↦ ⟨hb, h⟩⟩
    · exact ⟨0, fun h ↦ absurd h hne⟩
  choose b hb using hmin
  have hex := fun ε (hε : 0 < ε) ↦ hw.eventually_exists hδ h0 hσ hε
  have hmem : ∀ᶠ j in l, b j ∈ 𝓜.pull (y j) (κ j) (Λ (κ j)) := by
    filter_upwards [hex 1 one_pos] with j ⟨b', hb', _⟩ using (hb j ⟨b', hb'⟩).1
  have hbσ : Tendsto b l (𝓝 σ) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [hex ε hε] with j ⟨b', hb', hd⟩ using ((hb j ⟨b', hb'⟩).2 b' hb').trans_lt hd
  set w : ℕ → Cn 1 := fun j ↦ √((κ' j : ℝ) / κ j) • b j with hwdef
  have hwσ : Tendsto w l (𝓝 σ) := by
    have h := ht.smul hbσ
    rwa [one_smul] at h
  have hwM : ∀ᶠ j in l, ‖w j‖ < ‖σ‖ + 1 := hwσ.norm.eventually_lt_const (lt_add_one _)
  -- the values at `w j` tend to `f σ`
  have h1 : Tendsto (fun j ↦ 𝓜.loc (y j) (κ' j) (s j) (w j)) l (𝓝 (f σ)) := by
    refine ((hf.continuous.tendsto σ).comp hwσ).congr_dist ?_
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hlim (‖σ‖ + 1)) ε hε, hwM] with j hj hjw
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg]
    exact hj _ (mem_closedBall_zero_iff.2 hjw.le)
  -- and to `0`
  have h2 : Tendsto (fun j ↦ 𝓜.loc (y j) (κ' j) (s j) (w j)) l (𝓝 0) := by
    have hr : Tendsto (fun j : ℕ ↦ Real.exp ((‖σ‖ + 1) ^ 2) * (1 / ((j : ℝ) + 1))) l (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (Real.exp ((‖σ‖ + 1) ^ 2))
      rw [mul_zero] at h
      exact h.mono_left hl
    have hrad : ∀ᶠ j in l, ‖σ‖ + 1 < 𝓜.r₀ * √(κ' j : ℝ) := by
      obtain ⟨k₁, -, hk₁⟩ := 𝓜.exists_lt_mul_sqrt (‖σ‖ + 1)
      filter_upwards [hκt.eventually_ge_atTop k₁] with j hj using hk₁ _ hj
    refine squeeze_zero_norm' ?_ hr
    filter_upwards [hwM, hmem, hrad] with j hjw hjm hjr
    obtain ⟨e, -, he, hn⟩ := 𝓜.norm_loc (mem_univ (y j)) (hκ' j) (hjw.trans hjr) (s j)
    rw [hn, hwdef]
    simp only []
    rw [Real.sqrt_div (Nat.cast_nonneg _), 𝓜.T_smul_sqrt_div (y j) (hκ' j)]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (hsmall j _ hjm.2) (norm_nonneg _)
      (Real.exp_pos _).le
    have h3 : ‖w j‖ ^ 2 ≤ (‖σ‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hjw.le 2
    have h4 := (le_abs_self e).trans he
    simp only [hwdef, Real.sqrt_div (Nat.cast_nonneg (κ' j))] at h3 h4 ⊢
    linarith [sq_nonneg (‖σ‖ + 1)]
  exact tendsto_nhds_unique h1 h2

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- The weak limit of the sets `Σ` is dense. -/
private lemma dense_limit (𝓜 : LocalModel S V 1 univ)
    {Λ : ℕ → Finset X} {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {κ : ℕ → ℕ} {y : ℕ → X}
    (hκ : ∀ j, j + 1 ≤ κ j) {c r : ℝ}
    (hd : ∀ M η : ℝ, 0 ≤ M → 0 < η → ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ k ≥ k₁, ∀ y : X,
      ∀ z : Cn 1, ‖z‖ ≤ M → (1 + c) * (r / a y) ^ 2 ≤
        ((𝓜.pull y k (Λ k) ∩ closedBall z (r / a y + η)).ncard : ℝ))
    {α : ℝ} (hα : 0 < α) (ha : Tendsto (fun j ↦ a (y j)) l (𝓝 α)) {Γ₀ : Set (Cn 1)} {δ : ℝ}
    (hδ : 0 < δ) (hsep : ∀ j, IsSep δ (𝓜.pull (y j) (κ j) (Λ (κ j))))
    (h0 : IsSep δ Γ₀)
    (hw : TendstoWeakly (fun j ↦ 𝓜.pull (y j) (κ j) (Λ (κ j))) l Γ₀) (z : Cn 1) :
    ENNReal.ofReal ((1 + c) * (r / α) ^ 2) ≤ (Γ₀ ∩ closedBall z (r / α)).encard := by
  have hκt : Tendsto κ l atTop :=
    (tendsto_atTop_mono (fun j ↦ (Nat.le_succ j).trans (hκ j)) tendsto_id).mono_left hl
  have hrα : Tendsto (fun j ↦ r / a (y j)) l (𝓝 (r / α)) := tendsto_const_nhds.div ha hα.ne'
  have key : (1 + c) * (r / α) ^ 2 ≤ ((Γ₀ ∩ closedBall z (r / α)).ncard : ℝ) := by
    refine le_ncard_closedBall hδ h0 z fun R hR ↦ ?_
    set η := (R - r / α) / 3 with hη
    have hη0 : 0 < η := by
      rw [hη]
      linarith
    obtain ⟨k₁, -, hk₁⟩ := hd ‖z‖ η (norm_nonneg _) hη0
    refine le_of_tendsto ((hrα.pow 2).const_mul (1 + c)) ?_
    filter_upwards [hκt.eventually_ge_atTop k₁,
      hrα.eventually_lt_const (show r / α < r / α + η by linarith),
      eventually_ncard_le hδ (Eventually.of_forall hsep) h0 hw z (r / α + 2 * η) hη0]
      with j hj hja hjn
    refine (hk₁ _ hj (y j) z le_rfl).trans (Nat.cast_le.2 ?_)
    have e : r / α + 2 * η + η = R := by
      rw [hη]
      ring
    rw [e] at hjn
    refine le_trans (ncard_le_ncard (inter_subset_inter_right _ (closedBall_subset_closedBall ?_))
      (finite_inter_ball hδ (hsep j) z _)) hjn
    linarith
  rw [← (finite_inter_ball hδ h0 z (r / α)).cast_ncard_eq, ENat.toENNReal_coe,
    ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal key

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- There is no sequence of normalized sections at levels `κ' j ≈ κ j` that tend to `0` on
`Λ (κ j)`. -/
private lemma false_of_sequence (𝓜 : LocalModel S V 1 univ) (hiso : 𝓜.IsIsotropic a)
    {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ) {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hd : ∀ M η : ℝ, 0 ≤ M → 0 < η → ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ k ≥ k₁, ∀ y : X,
      ∀ z : Cn 1, ‖z‖ ≤ M → (1 + c) * (r / a y) ^ 2 ≤
        ((𝓜.pull y k (Λ k) ∩ closedBall z (r / a y + η)).ncard : ℝ))
    {κ κ' : ℕ → ℕ} {y : ℕ → X} {s : ℕ → X → ℂ} (hκ : ∀ j, j + 1 ≤ κ j) (hκκ : ∀ j, κ j ≤ κ' j)
    (hκ' : ∀ j, (κ' j : ℝ) ≤ (1 + 1 / (j + 1)) * κ j) (hs : ∀ j, s j ∈ S.H (κ' j))
    (h1 : ∀ j x, ‖s j x‖ ≤ 1) (hy : ∀ j, ‖s j (y j)‖ = 1)
    (hsmall : ∀ j, ∀ p ∈ Λ (κ j), ‖s j p‖ ≤ 1 / (j + 1)) : False := by
  have hκ1 : ∀ j, 1 ≤ κ j := fun j ↦ (Nat.le_add_left 1 j).trans (hκ j)
  have hκ'1 : ∀ j, 1 ≤ κ' j := fun j ↦ (hκ1 j).trans (hκκ j)
  set l : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hκt : Tendsto κ' l atTop := (tendsto_atTop_mono
    (fun j ↦ ((Nat.le_succ j).trans (hκ j)).trans (hκκ j)) tendsto_id).mono_left hl
  obtain ⟨f, hf, hfb, hlim⟩ := 𝓜.exists_tendsto_loc hκt (fun j ↦ mem_univ (y j)) hs h1
  -- `f 0 ≠ 0`
  have hfr : ∀ x : X, ‖𝓜.fr₀ x 0‖ = 1 := fun x ↦ by
    obtain ⟨e, he, h, -⟩ := 𝓜.norm_fr x (mem_univ x) 0 (mem_ball_self 𝓜.r₀_pos)
    rw [norm_zero, zero_pow three_ne_zero, mul_zero] at h
    rw [he, abs_nonpos_iff.1 h]
    simp
  have hf0 : ‖f 0‖ = 1 := by
    have h := ((hlim 0).tendsto_at (mem_closedBall_self le_rfl)).norm
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr fun j ↦ ?_)
    rw [loc, fr, 𝓜.T_zero', norm_mul, norm_pow, smul_zero, hfr, one_pow, one_mul, hy]
  -- the limit of `a (y j)`
  have hbd := fun x ↦ 𝓜.le_isotropic hiso rfl x
  have hC : 0 < 𝓜.C := one_pos.trans_le 𝓜.one_le_C
  obtain ⟨α, hα, haα⟩ := (isCompact_Icc (a := (√𝓜.C)⁻¹) (b := √𝓜.C)).ultrafilter_le_nhds
    (l.map fun j ↦ a (y j)) (le_principal_iff.2 (Ultrafilter.mem_map.2
      (univ_mem' fun j ↦ ⟨(hbd (y j)).1, (hbd (y j)).2.1⟩)))
  have hα0 : 0 < α := (inv_pos.2 (Real.sqrt_pos.2 hC)).trans_le hα.1
  obtain ⟨δ, hδ, hsep⟩ := hΛ
  have hsepΓ : ∀ j, IsSep (δ / 𝓜.C) (𝓜.pull (y j) (κ j) (Λ (κ j))) := fun j ↦
    𝓜.isSep_pull (mem_univ _) (hκ1 j) (hsep _ (hκ1 j))
  have hδC : 0 < δ / 𝓜.C := div_pos hδ hC
  obtain ⟨Γ₀, h0, hw⟩ := exists_tendstoWeakly l hδC (Eventually.of_forall hsepΓ)
  have ht : Tendsto (fun j ↦ √((κ' j : ℝ) / κ j)) l (𝓝 1) := by
    have h2 : Tendsto (fun j ↦ (κ' j : ℝ) / κ j) atTop (𝓝 1) := by
      have h3 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
      rw [add_zero] at h3
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
        (fun j ↦ ?_) fun j ↦ ?_
      · have : (0 : ℝ) < κ j := by exact_mod_cast hκ1 j
        rw [one_le_div this]
        exact_mod_cast hκκ j
      · have : (0 : ℝ) < κ j := by exact_mod_cast hκ1 j
        rw [div_le_iff₀ this]
        exact hκ' j
    have h3 := h2.sqrt
    rw [Real.sqrt_one] at h3
    exact h3.mono_left hl
  have hzero : ∀ σ ∈ Γ₀, f σ = 0 := fun σ hσ ↦
    𝓜.eq_zero_of_mem_limit hl hκ hκ'1 ht hκt hsmall hf hlim hδC h0 hw hσ
  have hf' : f = 0 := eq_zero_of_dense (div_pos hr hα0) hc
    (𝓜.dense_limit hl hκ hd hα0 haα hδC hsepΓ h0 hw) hf (C := 1)
    (fun z ↦ (hfb z).trans_eq (one_mul _).symm) hzero
  rw [hf'] at hf0
  simp at hf0

omit [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- Under the condition (47), in coordinates, `Λ` is sampling for the supremum norm at the levels
in `[k, (1 + ε) k]`. -/
theorem exists_sup_sampling_of_dense (𝓜 : LocalModel S V 1 univ) (hiso : 𝓜.IsIsotropic a)
    {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ) {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hd : ∀ M η : ℝ, 0 ≤ M → 0 < η → ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ k ≥ k₁, ∀ y : X,
      ∀ z : Cn 1, ‖z‖ ≤ M → (1 + c) * (r / a y) ^ 2 ≤
        ((𝓜.pull y k (Λ k) ∩ closedBall z (r / a y + η)).ncard : ℝ)) :
    ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ k' : ℕ, k ≤ k' →
      (k' : ℝ) ≤ (1 + ε) * k → ∀ s ∈ S.H k', ∀ m : ℝ, 0 ≤ m → (∀ p ∈ Λ k, ‖s p‖ ≤ m) →
        ∀ x, ‖s x‖ ≤ C * m := by
  by_contra hcon
  have key : ∀ j : ℕ, ∃ (k k' : ℕ) (y : X) (s : X → ℂ), j + 1 ≤ k ∧ k ≤ k' ∧
      (k' : ℝ) ≤ (1 + 1 / (j + 1)) * k ∧ s ∈ S.H k' ∧ (∀ x, ‖s x‖ ≤ 1) ∧ ‖s y‖ = 1 ∧
      ∀ p ∈ Λ k, ‖s p‖ ≤ 1 / (j + 1) := by
    intro j
    by_contra hj
    refine hcon ⟨1 / (j + 1), j + 1, by positivity, by simp, j + 1, Nat.le_add_left _ _,
      fun k hk k' hkk hk' s hs m hm hsm x ↦ by_contra fun hx ↦ hj ?_⟩
    rw [not_le] at hx
    have : Nonempty X := ⟨x⟩
    obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      ((S.isSectionSpace k').continuous_norm hs).continuousOn
    have hmax : ∀ z, ‖s z‖ ≤ ‖s y‖ := fun z ↦ hy (mem_univ z)
    have hjm : 0 ≤ ((j : ℝ) + 1) * m := by positivity
    have hy0 : 0 < ‖s y‖ := (hjm.trans_lt hx).trans_le (hmax x)
    have hn : ∀ z, ‖(((‖s y‖)⁻¹ : ℝ) : ℂ) * s z‖ = ‖s z‖ / ‖s y‖ := fun z ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hy0.le),
        inv_mul_eq_div]
    refine ⟨k, k', y, (((‖s y‖)⁻¹ : ℝ) : ℂ) • s, hk, hkk, hk', Submodule.smul_mem _ _ hs,
      fun z ↦ ?_, ?_, fun p hp ↦ ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, hn, div_le_one hy0]
      exact hmax z
    · rw [Pi.smul_apply, smul_eq_mul, hn, div_self hy0.ne']
    · rw [Pi.smul_apply, smul_eq_mul, hn, div_le_div_iff₀ hy0 (by positivity), one_mul]
      have h1 := mul_le_mul_of_nonneg_right (hsm p hp) (show (0 : ℝ) ≤ j + 1 by positivity)
      linarith [hmax x]
  choose κ κ' y s hκ hκκ hκ' hs h1 hy hsmall using key
  exact 𝓜.false_of_sequence hiso hΛ hc hr hd hκ hκκ hκ' hs h1 hy hsmall

end LocalModel

end FM
