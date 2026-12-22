/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Model.Limits
public import FeketeManifolds.Model.OneDim.Density

/-!
# Dimension one: sections that are almost Lagrange (p. 460)

A function `f` of the Bargmann–Fock space with `f 0 = 1` that vanishes on `Σ ∩ B(0, M) \ {0}` gives,
by the approximation property of the local model, a section `g` that is bounded, has
`‖g x‖ ≥ 1 - K / M` at the centre and `‖g‖ ≤ K / M` at the other points of `Λ`.
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace FM

/-- The weighted square of an entire function of finite Fock norm is integrable. -/
private lemma integrable_fock {f : Cn 1 → ℂ} (hf : Continuous f) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (h : fockSq f ≤ ENNReal.ofReal C₀) :
    Integrable (fun z ↦ ‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) ∧
      ∫ z, ‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) ≤ C₀ := by
  have hc : Continuous fun z ↦ ‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) := by fun_prop
  have h0 : ∀ z, 0 ≤ ‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) := fun z ↦ by positivity
  have hfin : ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hi := (lintegral_ofReal_ne_top_iff_integrable hc.aestronglyMeasurable
    (ae_of_all _ h0)).1 hfin
  refine ⟨hi, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hC₀,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)]
  exact h

/-- The sum over separated points of a function that is `F σ` holomorphic near `σ`, where `F σ`
differs from an `L²`-small function by a small multiple of `f`. -/
private lemma exists_sum_near_le {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Cm : ℝ, 0 < Cm ∧ ∀ (T : Finset (Cn 1)) (R B : ℝ) (G H : Cn 1 → ℝ) (F : Cn 1 → Cn 1 → ℂ),
      (∀ σ ∈ T, ∀ τ ∈ T, σ ≠ τ → 2 * ρ ≤ dist σ τ) → (∀ σ ∈ T, ‖σ‖ + ρ ≤ R) →
      (∀ σ ∈ T, DifferentiableOn ℂ (F σ) (ball σ ρ)) → IntegrableOn G (ball 0 R) →
      IntegrableOn H (ball 0 R) → (∀ z, 0 ≤ G z) → (∀ z, 0 ≤ H z) → 0 ≤ B →
      (∀ σ ∈ T, ∀ z ∈ ball σ ρ, ‖F σ z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) ≤ 2 * G z + 2 * B * H z) →
      ∑ σ ∈ T, ‖F σ σ‖ ^ 2 * Real.exp (-‖σ‖ ^ 2) ≤
        Cm * (2 * (∫ z in ball 0 R, G z) + 2 * B * ∫ z in ball 0 R, H z) := by
  obtain ⟨Cm, hCm, hsub⟩ := exists_norm_sq_le_setLIntegral (n := 1) hρ
  refine ⟨Cm, hCm, fun T R B G H F hsep hR hF hG hH hG0 hH0 hB hle ↦ ?_⟩
  set W : Cn 1 → ℝ := fun z ↦ 2 * G z + 2 * B * H z with hW
  have hWi : IntegrableOn W (ball 0 R) := (hG.const_mul 2).add (hH.const_mul (2 * B))
  have hW0 : ∀ z, 0 ≤ W z := fun z ↦ by
    have h1 := hG0 z
    have h2 := mul_nonneg hB (hH0 z)
    simp only [hW]
    linarith
  have hsubR : ∀ σ ∈ T, ball σ ρ ⊆ ball (0 : Cn 1) R := fun σ hσ ↦
    ball_subset_ball' (by rw [dist_zero_right, add_comm]; exact hR σ hσ)
  have h1 : ∀ σ ∈ T, ‖F σ σ‖ ^ 2 * Real.exp (-‖σ‖ ^ 2) ≤ Cm * ∫ z in ball σ ρ, W z := by
    intro σ hσ
    have hi : IntegrableOn W (ball σ ρ) := hWi.mono_set (hsubR σ hσ)
    have h := hsub (F σ) σ (hF σ hσ)
    have h2 : ∫⁻ z in ball σ ρ, ENNReal.ofReal (‖F σ z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) ≤
        ENNReal.ofReal (∫ z in ball σ ρ, W z) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hW0)]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      exact ENNReal.ofReal_le_ofReal (hle σ hσ z hz)
    have h3 := h.trans (mul_le_mul_right h2 _)
    rw [← ENNReal.ofReal_mul hCm.le] at h3
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hCm.le (integral_nonneg hW0))).1 h3
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hCm.le
  have hdisj : (T : Set (Cn 1)).Pairwise (Function.onFun Disjoint fun σ ↦ ball σ ρ) :=
    fun σ hσ τ hτ hne ↦ ball_disjoint_ball (by linarith [hsep σ hσ τ hτ hne])
  rw [← integral_biUnion_finset T (fun _ _ ↦ measurableSet_ball) hdisj
    fun σ hσ ↦ hWi.mono_set (hsubR σ hσ)]
  refine (setIntegral_mono_set hWi (ae_of_all _ hW0)
    (Eventually.of_forall (iUnion₂_subset hsubR))).trans_eq ?_
  simp only [hW]
  rw [integral_add (hG.const_mul 2) (hH.const_mul (2 * B)), integral_const_mul,
    integral_const_mul]

namespace LocalModel

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure] {S : SectionSystem X}
  (𝓜 : LocalModel S V 1 univ)

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- The size of a section and of its expression in coordinates are comparable on a fixed ball. -/
private lemma exists_norm_loc_bounds (R : ℝ) : ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ k ≥ k₁, ∀ x : X,
    R < 𝓜.r₀ * √(k : ℝ) ∧ ∀ (s : X → ℂ) (w : Cn 1), ‖w‖ ≤ R →
      ‖s (𝓜.T x k w)‖ ^ 2 ≤
        Real.exp 2 * (‖𝓜.loc x k s w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) ∧
      ‖𝓜.loc x k s w‖ ^ 2 * Real.exp (-‖w‖ ^ 2) ≤ Real.exp 2 * ‖s (𝓜.T x k w)‖ ^ 2 := by
  obtain ⟨k₂, hk₂, hr⟩ := 𝓜.exists_lt_mul_sqrt R
  have h4 : Tendsto (fun k : ℕ ↦ √(k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨k₃, hk₃⟩ := eventually_atTop.1 (h4.eventually_ge_atTop (𝓜.C * R ^ 3))
  refine ⟨max k₂ k₃, hk₂.trans (le_max_left _ _), fun k hk x ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₂.trans ((le_max_left _ _).trans hk)
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk1)
  have hRr := hr k ((le_max_left _ _).trans hk)
  refine ⟨hRr, fun s w hw ↦ ?_⟩
  obtain ⟨e, he, -, hn⟩ := 𝓜.norm_loc (mem_univ x) hk1 (hw.trans_lt hRr) s
  have hC : 0 ≤ 𝓜.C := zero_le_one.trans 𝓜.one_le_C
  have he1 : |e| ≤ 1 := by
    refine he.trans ((div_le_one hsk).2 (le_trans ?_ (hk₃ k ((le_max_right _ _).trans hk))))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 3) hC
  have he2 := abs_le.1 he1
  have key : ‖𝓜.loc x k s w‖ ^ 2 * Real.exp (-‖w‖ ^ 2) =
      Real.exp (2 * e) * ‖s (𝓜.T x k w)‖ ^ 2 := by
    rw [hn, mul_pow, ← Real.exp_natCast_mul, mul_right_comm, ← Real.exp_add]
    congr 2
    push_cast
    ring
  rw [key]
  constructor
  · rw [← mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp ?_)
    linarith [he2.1]
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith [he2.2])) (sq_nonneg _)

omit [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- `‖s‖²` is integrable in coordinates. -/
private lemma integrableOn_norm_sq_T (x : X) {k : ℕ} (hk : 1 ≤ k) {s : X → ℂ} (hs : s ∈ S.H k)
    {R : ℝ} (hR : R ≤ 𝓜.r₀ * √(k : ℝ)) :
    IntegrableOn (fun w ↦ ‖s (𝓜.T x k w)‖ ^ 2) (ball (0 : Cn 1) R) := by
  have hcont := (S.isSectionSpace k).continuous_norm hs
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  refine IntegrableOn.of_bound measure_ball_lt_top ?_ (B ^ 2) (ae_of_all _ fun w ↦ ?_)
  · exact (((hcont.comp_continuousOn (𝓜.continuousOn_T (mem_univ x) hk)).pow 2).mono
      (ball_subset_ball hR)).aestronglyMeasurable measurableSet_ball
  · have := hB (𝓜.T x k w) (mem_univ _)
    rw [norm_norm] at this
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) this 2

omit [V.IsOpenPosMeasure] in
/-- The integral of `‖s‖²` over the image of a ball, or a part of it, in coordinates. -/
private lemma setIntegral_shell_le {x : X} {k : ℕ} (hk : 1 ≤ k) {s : X → ℂ} (hs : s ∈ S.H k)
    {M R : ℝ} (hMR : M ≤ R) (hR : R < 𝓜.r₀ * √(k : ℝ)) :
    ∫ w in ball (0 : Cn 1) R \ ball 0 M, ‖s (𝓜.T x k w)‖ ^ 2 ≤
      𝓜.C * ((k : ℝ) * ∫ y in (𝓜.T x k '' ball 0 M)ᶜ, ‖s y‖ ^ 2 ∂V) := by
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hC : 0 < 𝓜.C := one_pos.trans_le 𝓜.one_le_C
  have hcont := (S.isSectionSpace k).continuous_norm hs
  have hsi : Integrable (fun y ↦ ‖s y‖ ^ 2) V :=
    (hcont.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hMm : MeasurableSet (𝓜.T x k '' ball 0 M) := by
    have hsub : ball (0 : Cn 1) (M / √(k : ℝ)) ⊆ ball 0 𝓜.r₀ :=
      ball_subset_ball ((div_le_iff₀ hsk).2 (hMR.trans hR.le))
    have e : (fun w : Cn 1 ↦ (√(k : ℝ))⁻¹ • w) '' ball 0 M = ball 0 (M / √(k : ℝ)) := by
      rw [image_smul, _root_.smul_ball (inv_ne_zero hsk.ne'), smul_zero, norm_inv,
        Real.norm_of_nonneg hsk.le, inv_mul_eq_div]
    have h := (𝓜.volume_image x (mem_univ x) _ hsub measurableSet_ball).1
    rwa [← e, image_image] at h
  set g : X → ℝ := (𝓜.T x k '' ball 0 M)ᶜ.indicator fun y ↦ ‖s y‖ ^ 2 with hg
  have hg0 : ∀ y, 0 ≤ g y := fun y ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
  have himage := 𝓜.integral_image (mem_univ x) hk hR.le g
  rw [pow_one] at himage
  have hle : ∫ y in 𝓜.T x k '' ball 0 R, g y ∂V ≤
      ∫ y in (𝓜.T x k '' ball 0 M)ᶜ, ‖s y‖ ^ 2 ∂V := by
    rw [← integral_indicator hMm.compl]
    exact setIntegral_le_integral (hsi.indicator hMm.compl) (ae_of_all _ hg0)
  set D := ball (0 : Cn 1) R \ ball 0 M
  have hDm : MeasurableSet D := measurableSet_ball.diff measurableSet_ball
  have hJ : ∀ w ∈ ball (0 : Cn 1) R, (√(k : ℝ))⁻¹ • w ∈ ball (0 : Cn 1) 𝓜.r₀ := fun w hw ↦
    𝓜.inv_sqrt_smul_mem hk ((mem_ball_zero_iff.1 hw).trans hR)
  have hgD : ∀ w ∈ D, g (𝓜.T x k w) = ‖s (𝓜.T x k w)‖ ^ 2 := by
    intro w hw
    refine indicator_of_mem (fun hmem ↦ ?_) _
    obtain ⟨w', hw', h⟩ := hmem
    have h1 : w' ∈ ball (0 : Cn 1) (𝓜.r₀ * √(k : ℝ)) :=
      ball_subset_ball (hMR.trans hR.le) hw'
    have h2 : w ∈ ball (0 : Cn 1) (𝓜.r₀ * √(k : ℝ)) := ball_subset_ball hR.le hw.1
    exact hw.2 (𝓜.injOn_T (mem_univ x) k h1 h2 h ▸ hw')
  have hsT : IntegrableOn (fun w ↦ ‖s (𝓜.T x k w)‖ ^ 2) D :=
    (𝓜.integrableOn_norm_sq_T x hk hs hR.le).mono_set sdiff_subset
  have h0 : ∀ w ∈ ball (0 : Cn 1) R, 0 ≤ g (𝓜.T x k w) * 𝓜.J₀ x ((√(k : ℝ))⁻¹ • w) :=
    fun w hw ↦ mul_nonneg (hg0 _)
      ((inv_pos.2 hC).le.trans (𝓜.J_mem x (mem_univ x) _ (hJ w hw)).1)
  have hgJ : IntegrableOn (fun w ↦ g (𝓜.T x k w) * 𝓜.J₀ x ((√(k : ℝ))⁻¹ • w)) (ball 0 R) := by
    have h1 : IntegrableOn (fun w ↦ g (𝓜.T x k w)) (ball 0 R) := by
      refine ((𝓜.integrableOn_norm_sq_T x hk hs hR.le).indicator
        (measurableSet_ball (x := (0 : Cn 1)) (ε := M)).compl).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
      by_cases hwM : w ∈ ball (0 : Cn 1) M
      · rw [indicator_of_notMem (notMem_compl_iff.2 hwM), hg,
          indicator_of_notMem (notMem_compl_iff.2 (mem_image_of_mem _ hwM))]
      · rw [indicator_of_mem (mem_compl hwM), hgD w ⟨hw, hwM⟩]
    refine Integrable.mul_bdd (c := 𝓜.C) h1 ?_ ?_
    · exact ((𝓜.continuousOn_J x (mem_univ x)).comp (continuous_const_smul _).continuousOn
        hJ).aestronglyMeasurable measurableSet_ball
    · filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
      rw [Real.norm_of_nonneg
        ((inv_pos.2 hC).le.trans (𝓜.J_mem x (mem_univ x) _ (hJ w hw)).1)]
      exact (𝓜.J_mem x (mem_univ x) _ (hJ w hw)).2.1
  have h1 : ∫ w in D, ‖s (𝓜.T x k w)‖ ^ 2 * 𝓜.C⁻¹ ≤
      ∫ w in ball (0 : Cn 1) R, g (𝓜.T x k w) * 𝓜.J₀ x ((√(k : ℝ))⁻¹ • w) := by
    refine le_trans (setIntegral_mono_on (hsT.mul_const _) (hgJ.mono_set sdiff_subset) hDm
      fun w hw ↦ ?_) (setIntegral_mono_set hgJ ?_
        (Eventually.of_forall (sdiff_subset (s := ball _ _))))
    · rw [hgD w hw]
      exact mul_le_mul_of_nonneg_left (𝓜.J_mem x (mem_univ x) _ (hJ w hw.1)).1 (sq_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with w hw using h0 w hw
  rw [integral_mul_const, ← himage] at h1
  have h2 := mul_le_mul_of_nonneg_right
    (h1.trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg k))) hC.le
  rw [inv_mul_cancel_right₀ hC.ne'] at h2
  linarith

omit [V.IsOpenPosMeasure] in
/-- The values of `s` at separated points that are far from the centre. -/
private lemma sum_far_le (hS : S.IsRegular V 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 ≤ M → ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ k ≥ k₁, ∀ x : X, ∀ Λ : Finset X,
      IsSeparatedAt δ k Λ → (∀ p ∈ Λ, p ∉ 𝓜.T x k '' ball 0 (M + 1)) → ∀ s ∈ S.H k,
        ∑ p ∈ Λ, ‖s p‖ ^ 2 ≤
          C * ((k : ℝ) * ∫ y in (𝓜.T x k '' ball 0 M)ᶜ, ‖s y‖ ^ 2 ∂V) := by
  obtain ⟨Cs, hCs, hsub⟩ := hS.submean 2 one_le_two
  have hC : 0 < 𝓜.C := one_pos.trans_le 𝓜.one_le_C
  set δ₁ := min (δ / 3) (min 1 (2 * 𝓜.C)⁻¹)
  have hδ₁0 : 0 < δ₁ := lt_min (by positivity) (lt_min one_pos (by positivity))
  have hδ₁1 : δ₁ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₁δ : δ₁ ≤ δ / 3 := min_le_left _ _
  have hCδ : 𝓜.C * δ₁ < 1 := by
    have h := mul_le_mul_of_nonneg_left
      (show δ₁ ≤ (2 * 𝓜.C)⁻¹ from (min_le_right _ _).trans (min_le_right _ _)) hC.le
    have e : 𝓜.C * (2 * 𝓜.C)⁻¹ = 1 / 2 := by field_simp
    linarith
  refine ⟨Cs / δ₁ ^ 2, by positivity, fun M hM ↦ ?_⟩
  obtain ⟨k₁, hk₁, hr⟩ := 𝓜.exists_lt_mul_sqrt (𝓜.C * (𝓜.C * M + δ₁) + (M + 1))
  refine ⟨k₁, hk₁, fun k hk x Λ hΛ hfar s hs ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₁.trans hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hrad := hr k hk
  have h1 : 0 ≤ 𝓜.C * (𝓜.C * M + δ₁) := by positivity
  set A := (𝓜.T x k '' ball 0 M)ᶜ
  have hcont := (S.isSectionSpace k).continuous_norm hs
  have hsi : Integrable (fun y ↦ ‖s y‖ ^ 2) V :=
    (hcont.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hball : ∀ p ∈ Λ, ball p (δ₁ / √(k : ℝ)) ⊆ A := by
    rintro p hp y hy ⟨w, hw, rfl⟩
    rw [mem_ball_zero_iff] at hw
    have hwr : ‖w‖ < 𝓜.r₀ * √(k : ℝ) := by linarith
    have hxy : dist x (𝓜.T x k w) ≤ 𝓜.C * M / √(k : ℝ) := by
      have h := 𝓜.sqrt_mul_dist_T_le x hk1 (w := 0) (w' := w)
        (by rw [norm_zero]; exact mul_pos 𝓜.r₀_pos hsk) hwr
      rw [𝓜.T_zero', dist_zero_left] at h
      rw [le_div_iff₀ hsk, mul_comm]
      exact h.trans (mul_le_mul_of_nonneg_left hw.le hC.le)
    have hyp : dist (𝓜.T x k w) p ≤ δ₁ / √(k : ℝ) := (mem_ball.1 hy).le
    have hxp : dist x p ≤ (𝓜.C * M + δ₁) / √(k : ℝ) := by
      rw [add_div]
      exact (dist_triangle _ _ _).trans (add_le_add hxy hyp)
    obtain ⟨v, -, hvr, rfl⟩ := 𝓜.exists_coord x p hk1 hxp (by linarith)
    refine hfar _ hp ⟨v, mem_ball_zero_iff.2 ?_, rfl⟩
    have h2 := 𝓜.dist_le_sqrt_mul_dist_T x hk1 hvr hwr
    have h3 : √(k : ℝ) * dist (𝓜.T x k v) (𝓜.T x k w) ≤ δ₁ := by
      rw [mul_comm, ← le_div_iff₀ hsk, dist_comm]
      exact hyp
    have h4 := h2.trans (mul_le_mul_of_nonneg_left h3 hC.le)
    rw [dist_eq_norm] at h4
    have := norm_le_norm_add_norm_sub' v w
    linarith
  have hpt : ∀ p ∈ Λ, ‖s p‖ ^ 2 ≤
      Cs / δ₁ ^ 2 * k * ∫ y in ball p (δ₁ / √(k : ℝ)), ‖s y‖ ^ 2 ∂V := by
    intro p _
    have h := hsub k hk1 s hs p δ₁ hδ₁0 hδ₁1
    simp only [Real.rpow_two] at h
    refine h.trans_eq ?_
    rw [mul_one, div_pow, Real.sq_sqrt hk0.le]
    ring
  have hdisj : (Λ : Set X).Pairwise
      (Function.onFun Disjoint fun p ↦ ball p (δ₁ / √(k : ℝ))) := by
    intro p hp q hq hpq
    refine ball_disjoint_ball (le_trans ?_ (hΛ p hp q hq hpq))
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hsk.le
  have hsum : ∑ p ∈ Λ, ∫ y in ball p (δ₁ / √(k : ℝ)), ‖s y‖ ^ 2 ∂V ≤ ∫ y in A, ‖s y‖ ^ 2 ∂V := by
    rw [← integral_biUnion_finset Λ (fun _ _ ↦ measurableSet_ball) hdisj
      fun _ _ ↦ hsi.integrableOn]
    exact setIntegral_mono_set hsi.integrableOn (ae_of_all _ fun y ↦ sq_nonneg _)
      (Eventually.of_forall (iUnion₂_subset hball))
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact mul_le_mul_of_nonneg_left hsum hk0.le

omit [V.IsOpenPosMeasure] in
/-- The estimates of an approximating section in coordinates, on the ball of radius `2M`. -/
private lemma coordinate_bounds (M : ℝ) (hM : 0 ≤ M) : ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ k ≥ k₁, ∀ x : X,
    ∀ (χ : Cn 1 → ℝ) (f : Cn 1 → ℂ), Continuous χ → Continuous f → (∀ w, M ≤ ‖w‖ → χ w = 0) →
      ∀ s ∈ S.H k, ∀ E : ℝ, 𝓜.IsApprox x k M χ f s E →
        IntegrableOn (fun w ↦ ‖χ w * f w - 𝓜.loc x k s w‖ ^ 2 * Real.exp (-‖w‖ ^ 2))
          (ball 0 (2 * M)) ∧
        ∫ w in ball (0 : Cn 1) (2 * M), ‖χ w * f w - 𝓜.loc x k s w‖ ^ 2 * Real.exp (-‖w‖ ^ 2) ≤
          (1 + Real.exp 2 * 𝓜.C) * E := by
  obtain ⟨k₂, hk₂, hb⟩ := 𝓜.exists_norm_loc_bounds (2 * M)
  refine ⟨k₂, hk₂, fun k hk x χ f hχ hf hχ0 s hs E happ ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₂.trans hk
  obtain ⟨hR, hbd⟩ := hb k hk x
  have hC : 0 ≤ 𝓜.C := zero_le_one.trans 𝓜.one_le_C
  set G : Cn 1 → ℝ := fun w ↦ ‖χ w * f w - 𝓜.loc x k s w‖ ^ 2 * Real.exp (-‖w‖ ^ 2) with hG
  have hloc : ContinuousOn (𝓜.loc x k s) (ball 0 (𝓜.r₀ * √(k : ℝ))) :=
    (𝓜.differentiableOn_loc (mem_univ x) hk1 hs).continuousOn
  have hGc : ContinuousOn G (closedBall 0 (2 * M)) := by
    have h1 : ContinuousOn (fun w ↦ (χ w : ℂ) * f w - 𝓜.loc x k s w) (closedBall 0 (2 * M)) :=
      ((Complex.continuous_ofReal.comp hχ).mul hf).continuousOn.sub
        (hloc.mono (closedBall_subset_ball hR))
    exact (h1.norm.pow 2).mul (by fun_prop : Continuous fun w : Cn 1 ↦
      Real.exp (-‖w‖ ^ 2)).continuousOn
  have hGi : IntegrableOn G (ball 0 (2 * M)) :=
    (hGc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  refine ⟨hGi, ?_⟩
  have hMR : M ≤ 2 * M := by linarith
  have hshell : ∫ w in ball (0 : Cn 1) (2 * M) \ ball 0 M, G w ≤ Real.exp 2 * (𝓜.C * E) := by
    have h1 : ∫ w in ball (0 : Cn 1) (2 * M) \ ball 0 M, G w ≤
        ∫ w in ball (0 : Cn 1) (2 * M) \ ball 0 M, Real.exp 2 * ‖s (𝓜.T x k w)‖ ^ 2 := by
      refine setIntegral_mono_on (hGi.mono_set sdiff_subset)
        (((𝓜.integrableOn_norm_sq_T x hk1 hs hR.le).mono_set sdiff_subset).const_mul _)
        (measurableSet_ball.diff measurableSet_ball) fun w hw ↦ ?_
      have hwM : M ≤ ‖w‖ := by
        have := hw.2
        rwa [mem_ball_zero_iff, not_lt] at this
      simp only [hG, hχ0 w hwM, Complex.ofReal_zero, zero_mul, zero_sub, norm_neg]
      exact (hbd s w (mem_ball_zero_iff.1 hw.1).le).2
    refine h1.trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact (𝓜.setIntegral_shell_le hk1 hs hMR hR).trans (mul_le_mul_of_nonneg_left
      (by simpa only [pow_one] using happ.2) hC)
  have hsplit := integral_inter_add_sdiff (μ := volume) (s := ball (0 : Cn 1) (2 * M))
    (t := ball 0 M) (f := G) measurableSet_ball hGi
  rw [inter_eq_right.2 (ball_subset_ball hMR)] at hsplit
  have h2 : ∫ w in ball (0 : Cn 1) M, G w ≤ E := happ.1
  linarith

omit [CompactSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- The `L²` norm of an approximating section on the image of the ball. -/
private lemma inside_le {x : X} {k : ℕ} (hk : 1 ≤ k) {s : X → ℂ} (hs : s ∈ S.H k) {M E : ℝ}
    (hM : 0 ≤ M) (hR : 2 * M < 𝓜.r₀ * √(k : ℝ))
    (hbd : ∀ (s : X → ℂ) (w : Cn 1), ‖w‖ ≤ 2 * M →
      ‖s (𝓜.T x k w)‖ ^ 2 ≤
        Real.exp 2 * (‖𝓜.loc x k s w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) ∧
      ‖𝓜.loc x k s w‖ ^ 2 * Real.exp (-‖w‖ ^ 2) ≤ Real.exp 2 * ‖s (𝓜.T x k w)‖ ^ 2)
    {χ : Cn 1 → ℝ} {f : Cn 1 → ℂ} (happ : 𝓜.IsApprox x k M χ f s E) (hχ : Continuous χ)
    (hf : Continuous f) (hχ01 : ∀ w, 0 ≤ χ w ∧ χ w ≤ 1)
    (hfi : IntegrableOn (fun w ↦ ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) (ball 0 M)) :
    (k : ℝ) * ∫ y in 𝓜.T x k '' ball 0 M, ‖s y‖ ^ 2 ∂V ≤ Real.exp 2 * 𝓜.C *
      (2 * E + 2 * ∫ w in ball (0 : Cn 1) M, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) := by
  have hC : 0 < 𝓜.C := one_pos.trans_le 𝓜.one_le_C
  have hMR : M ≤ 𝓜.r₀ * √(k : ℝ) := by linarith
  set G : Cn 1 → ℝ := fun w ↦ ‖χ w * f w - 𝓜.loc x k s w‖ ^ 2 * Real.exp (-‖w‖ ^ 2) with hG
  set W : Cn 1 → ℝ := fun w ↦ ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2) with hW
  have hGi : IntegrableOn G (ball 0 M) := by
    have h1 : ContinuousOn (fun w ↦ (χ w : ℂ) * f w - 𝓜.loc x k s w) (closedBall 0 M) :=
      ((Complex.continuous_ofReal.comp hχ).mul hf).continuousOn.sub
        ((𝓜.differentiableOn_loc (mem_univ x) hk hs).continuousOn.mono
          (closedBall_subset_ball (by linarith)))
    have h2 : ContinuousOn G (closedBall 0 M) :=
      (h1.norm.pow 2).mul (by fun_prop : Continuous fun w : Cn 1 ↦
        Real.exp (-‖w‖ ^ 2)).continuousOn
    exact (h2.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  change _ ≤ Real.exp 2 * 𝓜.C * (2 * E + 2 * ∫ w in ball (0 : Cn 1) M, W w)
  have h := 𝓜.integral_image (mem_univ x) hk hMR fun y ↦ ‖s y‖ ^ 2
  rw [pow_one] at h
  rw [h]
  have hpt : ∀ w ∈ ball (0 : Cn 1) M,
      ‖s (𝓜.T x k w)‖ ^ 2 * 𝓜.J₀ x ((√(k : ℝ))⁻¹ • w) ≤
        Real.exp 2 * 𝓜.C * (2 * G w + 2 * W w) := by
    intro w hw
    have hw' := mem_ball_zero_iff.1 hw
    have hJ := 𝓜.J_mem x (mem_univ x) _ (𝓜.inv_sqrt_smul_mem hk (hw'.trans_le hMR))
    have h1 := (hbd s w (by linarith)).1
    have h2 : ‖𝓜.loc x k s w‖ ^ 2 * Real.exp (-‖w‖ ^ 2) ≤ 2 * G w + 2 * W w := by
      have hn : ‖𝓜.loc x k s w‖ ≤ ‖χ w * f w - 𝓜.loc x k s w‖ + ‖f w‖ := by
        have h3 := norm_le_norm_add_norm_sub ((χ w : ℂ) * f w) (𝓜.loc x k s w)
        have h4 : ‖(χ w : ℂ) * f w‖ ≤ ‖f w‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ01 w).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 w).2
        linarith
      have h5 := (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans add_sq_le
      refine (mul_le_mul_of_nonneg_right h5 (Real.exp_pos (-‖w‖ ^ 2)).le).trans_eq ?_
      simp only [hG, hW]
      ring
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos 2).le)
    refine (mul_le_mul h3 hJ.2.1 ((inv_pos.2 hC).le.trans hJ.1)
      (mul_nonneg (Real.exp_pos 2).le (le_trans (by positivity) h2))).trans_eq ?_
    ring
  have hRi : IntegrableOn (fun w ↦ Real.exp 2 * 𝓜.C * (2 * G w + 2 * W w)) (ball 0 M) :=
    ((hGi.const_mul 2).add (hfi.const_mul 2)).const_mul _
  refine (integral_mono_of_nonneg ?_ hRi ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    exact mul_nonneg (sq_nonneg _) ((inv_pos.2 hC).le.trans (𝓜.J_mem x (mem_univ x) _
      (𝓜.inv_sqrt_smul_mem hk ((mem_ball_zero_iff.1 hw).trans_le hMR))).1)
  · filter_upwards [ae_restrict_mem measurableSet_ball] with w hw using hpt w hw
  rw [integral_const_mul, integral_add (hGi.const_mul 2) (hfi.const_mul 2),
    integral_const_mul, integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_left happ.1 zero_le_two) le_rfl

omit [V.IsOpenPosMeasure] in
/-- The global `L²` bound of an approximating section. -/
private lemma total_le {x : X} {k : ℕ} (hk : 1 ≤ k) {s : X → ℂ} (hs : s ∈ S.H k) {M E : ℝ}
    (hM : 0 ≤ M) (hR : 2 * M < 𝓜.r₀ * √(k : ℝ))
    (hbd : ∀ (s : X → ℂ) (w : Cn 1), ‖w‖ ≤ 2 * M →
      ‖s (𝓜.T x k w)‖ ^ 2 ≤
        Real.exp 2 * (‖𝓜.loc x k s w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) ∧
      ‖𝓜.loc x k s w‖ ^ 2 * Real.exp (-‖w‖ ^ 2) ≤ Real.exp 2 * ‖s (𝓜.T x k w)‖ ^ 2)
    {χ : Cn 1 → ℝ} {f : Cn 1 → ℂ} (happ : 𝓜.IsApprox x k M χ f s E) (hχ : Continuous χ)
    (hf : Continuous f) (hχ01 : ∀ w, 0 ≤ χ w ∧ χ w ≤ 1)
    (hfi : IntegrableOn (fun w ↦ ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) (ball 0 M)) :
    (k : ℝ) * ∫ y, ‖s y‖ ^ 2 ∂V ≤ Real.exp 2 * 𝓜.C *
      (2 * E + 2 * ∫ w in ball (0 : Cn 1) M, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) + E := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have : 0 < 𝓜.C := one_pos.trans_le 𝓜.one_le_C
  have hMR : M ≤ 𝓜.r₀ * √(k : ℝ) := by linarith
  have hMm : MeasurableSet (𝓜.T x k '' ball 0 M) := by
    have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
    have hsub : ball (0 : Cn 1) (M / √(k : ℝ)) ⊆ ball 0 𝓜.r₀ :=
      ball_subset_ball ((div_le_iff₀ hsk).2 hMR)
    have e : (fun w : Cn 1 ↦ (√(k : ℝ))⁻¹ • w) '' ball 0 M = ball 0 (M / √(k : ℝ)) := by
      rw [image_smul, _root_.smul_ball (inv_ne_zero hsk.ne'), smul_zero, norm_inv,
        Real.norm_of_nonneg hsk.le, inv_mul_eq_div]
    have h := (𝓜.volume_image x (mem_univ x) _ hsub measurableSet_ball).1
    rwa [← e, image_image] at h
  have hsi : Integrable (fun y ↦ ‖s y‖ ^ 2) V :=
    (((S.isSectionSpace k).continuous_norm hs).pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hin := 𝓜.inside_le hk hs hM hR hbd happ hχ hf hχ01 hfi
  have hout : (k : ℝ) * ∫ y in (𝓜.T x k '' ball 0 M)ᶜ, ‖s y‖ ^ 2 ∂V ≤ E := by
    simpa only [pow_one] using happ.2
  rw [← integral_add_compl hMm hsi, mul_add]
  exact add_le_add hin hout

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- The values of `loc s - χ f` at the points of `Σ` near the centre. -/
private lemma sum_loc_le {Cm ρ : ℝ}
    (hnear : ∀ (T : Finset (Cn 1)) (R B : ℝ) (G H : Cn 1 → ℝ) (F : Cn 1 → Cn 1 → ℂ),
      (∀ σ ∈ T, ∀ τ ∈ T, σ ≠ τ → 2 * ρ ≤ dist σ τ) → (∀ σ ∈ T, ‖σ‖ + ρ ≤ R) →
      (∀ σ ∈ T, DifferentiableOn ℂ (F σ) (ball σ ρ)) → IntegrableOn G (ball 0 R) →
      IntegrableOn H (ball 0 R) → (∀ z, 0 ≤ G z) → (∀ z, 0 ≤ H z) → 0 ≤ B →
      (∀ σ ∈ T, ∀ z ∈ ball σ ρ, ‖F σ z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) ≤ 2 * G z + 2 * B * H z) →
      ∑ σ ∈ T, ‖F σ σ‖ ^ 2 * Real.exp (-‖σ‖ ^ 2) ≤
        Cm * (2 * (∫ z in ball 0 R, G z) + 2 * B * ∫ z in ball 0 R, H z))
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) {δ : ℝ} (hρδ : ρ ≤ δ / 𝓜.C / 3)
    (hCm : 0 ≤ Cm) {x : X} {k : ℕ} (hk : 1 ≤ k) {s : X → ℂ} (hs : s ∈ S.H k) {Λ : Finset X}
    (hΛ : IsSeparatedAt δ k Λ) {M CA C₀ A : ℝ} (hM : 2 ≤ M) (hCA : 0 ≤ CA)
    {f : Cn 1 → ℂ} (hf : Differentiable ℂ f)
    (hfi : Integrable (fun z ↦ ‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)))
    (hfint : ∫ z, ‖f z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) ≤ C₀) {χ : Cn 1 → ℝ}
    (hχlip : ∀ w w', |χ w - χ w'| ≤ CA / M * dist w w')
    (hGi : IntegrableOn (fun w ↦ ‖χ w * f w - 𝓜.loc x k s w‖ ^ 2 * Real.exp (-‖w‖ ^ 2))
      (ball 0 (2 * M)))
    (hGint : ∫ w in ball (0 : Cn 1) (2 * M),
      ‖χ w * f w - 𝓜.loc x k s w‖ ^ 2 * Real.exp (-‖w‖ ^ 2) ≤ A)
    (hR : 2 * M < 𝓜.r₀ * √(k : ℝ)) (T : Finset (Cn 1))
    (hT : ∀ σ ∈ T, σ ∈ 𝓜.pull x k Λ ∧ ‖σ‖ < M + 1) :
    ∑ σ ∈ T, ‖𝓜.loc x k s σ - χ σ * f σ‖ ^ 2 * Real.exp (-‖σ‖ ^ 2) ≤
      Cm * (2 * A + 2 * CA ^ 2 * C₀ / M ^ 2) := by
  have : 0 < 𝓜.C := one_pos.trans_le 𝓜.one_le_C
  have hM0 : 0 < M := by linarith
  set G : Cn 1 → ℝ := fun w ↦ ‖χ w * f w - 𝓜.loc x k s w‖ ^ 2 * Real.exp (-‖w‖ ^ 2) with hG
  set W : Cn 1 → ℝ := fun w ↦ ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2) with hW
  have hW0 : ∀ w, 0 ≤ W w := fun w ↦ by positivity
  have hsep := 𝓜.isSep_pull (mem_univ x) hk hΛ
  have h := hnear T (2 * M) ((CA / M) ^ 2) G W (fun σ z ↦ 𝓜.loc x k s z - χ σ * f z)
    (fun σ hσ τ hτ hne ↦ le_trans (by linarith)
      (hsep σ (hT σ hσ).1 τ (hT τ hτ).1 hne))
    (fun σ hσ ↦ by linarith [(hT σ hσ).2])
    (fun σ hσ ↦ ?_) hGi hfi.integrableOn (fun w ↦ by positivity) hW0 (sq_nonneg _)
    (fun σ _ z hz ↦ ?_)
  · refine h.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hGint zero_le_two) ?_) hCm)
    have h1 := mul_le_mul_of_nonneg_left
      ((setIntegral_le_integral (s := ball 0 (2 * M)) hfi (ae_of_all _ hW0)).trans hfint)
      (show 0 ≤ 2 * (CA / M) ^ 2 by positivity)
    exact h1.trans_eq (by ring)
  · refine ((𝓜.differentiableOn_loc (mem_univ x) hk hs).mono (ball_subset_ball' ?_)).sub
      (hf.differentiableOn.const_mul _)
    rw [dist_zero_right]
    linarith [(hT σ hσ).2]
  · have hsplit : 𝓜.loc x k s z - χ σ * f z =
        -((χ z * f z - 𝓜.loc x k s z)) + ((χ z - χ σ : ℝ) : ℂ) * f z := by
      push_cast
      ring
    have hchi : |χ z - χ σ| ≤ CA / M := by
      refine (hχlip z σ).trans (mul_le_of_le_one_right (div_nonneg hCA hM0.le) ?_)
      linarith [(mem_ball.1 hz)]
    have hn : ‖𝓜.loc x k s z - χ σ * f z‖ ≤
        ‖χ z * f z - 𝓜.loc x k s z‖ + CA / M * ‖f z‖ := by
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add (norm_neg _).le ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hchi (norm_nonneg _)
    have h2 := (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans add_sq_le
    refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-‖z‖ ^ 2)).le).trans_eq ?_
    simp only [hG, hW]
    ring

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- A section whose expression in coordinates is close to `1` at `0` is large at the centre. -/
private lemma one_sub_le_norm {x : X} {k : ℕ} (hk : 1 ≤ k) (s : X → ℂ) {B : ℝ}
    (h : ‖𝓜.loc x k s 0 - 1‖ ≤ B) : 1 - B ≤ ‖s x‖ := by
  have h0 : ‖(0 : Cn 1)‖ < 𝓜.r₀ * √(k : ℝ) := by
    rw [norm_zero]
    exact mul_pos 𝓜.r₀_pos (Real.sqrt_pos.2 (by exact_mod_cast hk))
  have h2 : ‖𝓜.loc x k s 0‖ = ‖s x‖ := by
    obtain ⟨e, he, -, hn⟩ := 𝓜.norm_loc (mem_univ x) hk h0 s
    rw [norm_zero, zero_pow three_ne_zero, mul_zero, zero_div] at he
    rw [hn, abs_nonpos_iff.1 he, 𝓜.T_zero']
    simp
  have h3 := norm_sub_norm_le (1 : ℂ) (𝓜.loc x k s 0)
  rw [norm_one, norm_sub_rev, h2] at h3
  linarith

/-- A number is at most `K / M` if its square is at most `B / M²` and `√B ≤ K`. -/
private lemma le_div_of_sq_le {u B K M : ℝ} (h : u ^ 2 ≤ B / M ^ 2) (hB : 0 ≤ B)
    (hBK : √B ≤ K) (hM : 0 < M) : u ≤ K / M := by
  have hK : 0 ≤ K := (Real.sqrt_nonneg _).trans hBK
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (h.trans ?_)
  rw [div_pow]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  exact (Real.sq_sqrt hB).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hBK 2)

omit [V.IsOpenPosMeasure] in
/-- The supremum of a section with a bound of the `L²` norm, by (10). -/
private lemma norm_sq_le_of_total {Cs : ℝ}
    (hsub : ∀ k : ℕ, 1 ≤ k → ∀ s ∈ S.H k, ∀ z, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ‖s z‖ ^ (2 : ℝ) ≤ Cs * (√k / δ) ^ (2 * 1) * ∫ x in ball z (δ / √k), ‖s x‖ ^ (2 : ℝ) ∂V)
    (hCs : 0 ≤ Cs) {k : ℕ} (hk : 1 ≤ k) {s : X → ℂ} (hs : s ∈ S.H k) {B : ℝ}
    (htotal : (k : ℝ) * ∫ y, ‖s y‖ ^ 2 ∂V ≤ B) (y : X) : ‖s y‖ ^ 2 ≤ Cs * B := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsi : Integrable (fun y ↦ ‖s y‖ ^ 2) V :=
    (((S.isSectionSpace k).continuous_norm hs).pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h := hsub k hk s hs y 1 one_pos le_rfl
  simp only [Real.rpow_two, div_one, mul_one] at h
  rw [Real.sq_sqrt hk0.le] at h
  refine h.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ htotal) hCs
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hsi
    (ae_of_all _ fun _ ↦ sq_nonneg _)) hk0.le

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V] [V.IsOpenPosMeasure] in
/-- The value of `s` at a point of `Λ` other than the centre. -/
private lemma norm_sq_le_of_ne {x p : X} {k : ℕ} {s : X → ℂ} {Λ : Finset X} {M B₁ B₂ : ℝ}
    (hM : 2 ≤ M) (hR : 2 * M < 𝓜.r₀ * √(k : ℝ))
    (hbd : ∀ (s : X → ℂ) (w : Cn 1), ‖w‖ ≤ 2 * M → ‖s (𝓜.T x k w)‖ ^ 2 ≤
      Real.exp 2 * (‖𝓜.loc x k s w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)))
    {χ : Cn 1 → ℝ} {f : Cn 1 → ℂ} (hχ0 : ∀ w, M ≤ ‖w‖ → χ w = 0)
    (hzero : ∀ σ ∈ 𝓜.pull x k Λ, ‖σ‖ < M → σ ≠ 0 → f σ = 0)
    (hnear : ∀ T : Finset (Cn 1), (∀ σ ∈ T, σ ∈ 𝓜.pull x k Λ ∧ ‖σ‖ < M + 1) →
      ∑ σ ∈ T, ‖𝓜.loc x k s σ - χ σ * f σ‖ ^ 2 * Real.exp (-‖σ‖ ^ 2) ≤ B₁ / M ^ 2)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hfar : p ∉ 𝓜.T x k '' ball 0 (M + 1) → ‖s p‖ ^ 2 ≤ B₂ / M ^ 2) (hp : p ∈ Λ)
    (hpx : p ≠ x) : ‖s p‖ ^ 2 ≤ (Real.exp 2 * B₁ + B₂) / M ^ 2 := by
  by_cases hmem : p ∈ 𝓜.T x k '' ball 0 (M + 1)
  · obtain ⟨σ, hσ, rfl⟩ := hmem
    rw [mem_ball_zero_iff] at hσ
    have hσ0 : σ ≠ 0 := fun h ↦ hpx (by rw [h, 𝓜.T_zero'])
    have hσ2 : ‖σ‖ ≤ 2 * M := by linarith
    have hσmem : σ ∈ 𝓜.pull x k Λ := ⟨mem_ball_zero_iff.2 (hσ2.trans_lt hR), hp⟩
    have h := hnear {σ} fun τ hτ ↦ by
      rw [Finset.mem_singleton.1 hτ]
      exact ⟨hσmem, hσ⟩
    have hχf : (χ σ : ℂ) * f σ = 0 := by
      rcases lt_or_ge ‖σ‖ M with h1 | h1
      · rw [hzero σ hσmem h1 hσ0, mul_zero]
      · rw [hχ0 σ h1, Complex.ofReal_zero, zero_mul]
    rw [Finset.sum_singleton, hχf, sub_zero] at h
    refine ((hbd s σ hσ2).trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hB₂) (sq_nonneg _)
  · exact (hfar hmem).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left
      (mul_nonneg (Real.exp_pos _).le hB₁)) (sq_nonneg _))

omit [V.IsOpenPosMeasure] in
/-- **The almost Lagrange sections** (p. 460). -/
theorem exists_almost_lagrange (hS : S.IsRegular V 1) (hA : 𝓜.HasApprox) {δ C₀ : ℝ} (hδ : 0 < δ)
    (hC₀ : 0 ≤ C₀) : ∃ K : ℝ, 0 < K ∧ ∀ M : ℝ, 2 ≤ M → ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ k ≥ k₁, ∀ x : X,
      ∀ Λ : Finset X, IsSeparatedAt δ k Λ → x ∈ Λ → ∀ f : Cn 1 → ℂ, Differentiable ℂ f →
        f 0 = 1 → fockSq f ≤ ENNReal.ofReal C₀ →
        (∀ σ ∈ 𝓜.pull x k Λ, ‖σ‖ < M → σ ≠ 0 → f σ = 0) →
          ∃ g ∈ S.H k, 1 - K / M ≤ ‖g x‖ ∧ (∀ y, ‖g y‖ ≤ K) ∧
            ∀ p ∈ Λ, p ≠ x → ‖g p‖ ≤ K / M := by
  obtain ⟨CA, hCA, happrox⟩ := hA
  have hC : 0 < 𝓜.C := one_pos.trans_le 𝓜.one_le_C
  set ρ := min (δ / 𝓜.C / 3) (1 / 2)
  have hρ0 : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ1 : ρ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨Cm, hCm, hnear⟩ := exists_sum_near_le hρ0
  obtain ⟨Cf, hCf, hfar⟩ := 𝓜.sum_far_le hS hδ
  obtain ⟨Cs, hCs, hsub⟩ := hS.submean 2 one_le_two
  set E₀ := CA * C₀ with hE₀
  have hE₀0 : 0 ≤ E₀ := mul_nonneg hCA.le hC₀
  set B₁ := Cm * (2 * ((1 + Real.exp 2 * 𝓜.C) * E₀) + 2 * CA ^ 2 * C₀) with hB₁
  set B₂ := Real.exp 2 * B₁ + Cf * E₀
  set B₃ := Cs * (Real.exp 2 * 𝓜.C * (2 * E₀ + 2 * C₀) + E₀) with hB₃
  have hB₁0 : 0 ≤ B₁ := by positivity
  have hB₂0 : 0 ≤ B₂ := by positivity
  have hB₃0 : 0 ≤ B₃ := by positivity
  set K := 1 + √B₁ + √B₂ + √B₃
  refine ⟨K, by positivity, fun M hM ↦ ?_⟩
  have hM0 : 0 < M := by linarith
  obtain ⟨k₂, hk₂, h16⟩ := happrox M (by linarith)
  obtain ⟨k₃, -, hcoord⟩ := 𝓜.coordinate_bounds M hM0.le
  obtain ⟨k₄, -, hfar4⟩ := hfar M hM0.le
  obtain ⟨k₅, -, hbds⟩ := 𝓜.exists_norm_loc_bounds (2 * M)
  refine ⟨max k₂ (max k₃ (max k₄ k₅)), hk₂.trans (le_max_left _ _),
    fun k hk x Λ hΛ hx f hf hf0 hfock hzero ↦ ?_⟩
  simp only [ge_iff_le, max_le_iff] at hk
  obtain ⟨hk2, hk3, hk4, hk5⟩ := hk
  have hk1 : 1 ≤ k := hk₂.trans hk2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  obtain ⟨-, χ, hχ, hχ01, hχ1, hχ0, hχlip, happ⟩ := h16 k hk2
  obtain ⟨s, hs, hsapp⟩ := happ x (mem_univ x) f hf.differentiableOn
  obtain ⟨hfi, hfint⟩ := integrable_fock hf.continuous hC₀ hfock
  set W : Cn 1 → ℝ := fun w ↦ ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)
  have hW0 : ∀ w, 0 ≤ W w := fun w ↦ by positivity
  have hWball : ∀ R, ∫ w in ball (0 : Cn 1) R, W w ≤ C₀ := fun R ↦
    (setIntegral_le_integral hfi (ae_of_all _ hW0)).trans hfint
  set E := CA / M ^ 2 * ∫ w in ball (0 : Cn 1) M, W w with hE
  have hEle : E ≤ E₀ / M ^ 2 := by
    rw [hE, hE₀, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hWball M) hCA.le) (sq_nonneg _)
  have hEle' : E ≤ E₀ := hEle.trans (div_le_self hE₀0 (one_le_pow₀ (by linarith)))
  obtain ⟨hGi, hGint⟩ := hcoord k hk3 x χ f hχ hf.continuous hχ0 s hs E hsapp
  obtain ⟨hR, hbd⟩ := hbds k hk5 x
  set G : Cn 1 → ℝ := fun w ↦ ‖χ w * f w - 𝓜.loc x k s w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)
  have : ∀ w, 0 ≤ G w := fun w ↦ by positivity
  -- the points near the centre
  have hnearsum : ∀ T : Finset (Cn 1), (∀ σ ∈ T, σ ∈ 𝓜.pull x k Λ ∧ ‖σ‖ < M + 1) →
      ∑ σ ∈ T, ‖𝓜.loc x k s σ - χ σ * f σ‖ ^ 2 * Real.exp (-‖σ‖ ^ 2) ≤ B₁ / M ^ 2 := by
    intro T hT
    have h := 𝓜.sum_loc_le hnear hρ0 hρ1 (min_le_left _ _) hCm.le hk1 hs hΛ hM hCA.le hf
      hfi hfint hχlip hGi (hGint.trans (mul_le_mul_of_nonneg_left hEle (by positivity))) hR T hT
    refine h.trans_eq ?_
    rw [hB₁]
    ring
  -- the centre
  have h0mem : (0 : Cn 1) ∈ 𝓜.pull x k Λ := by
    refine ⟨mem_ball_self (mul_pos 𝓜.r₀_pos (Real.sqrt_pos.2 hk0)), ?_⟩
    rw [𝓜.T_zero']
    exact hx
  have hcentre : 1 - K / M ≤ ‖s x‖ := by
    have h := hnearsum {0} fun σ hσ ↦ by
      rw [Finset.mem_singleton.1 hσ, norm_zero]
      exact ⟨h0mem, by linarith⟩
    rw [Finset.sum_singleton, hχ1 0 (by rw [norm_zero]; positivity), hf0, norm_zero,
      zero_pow two_ne_zero, neg_zero, Real.exp_zero, mul_one, Complex.ofReal_one, mul_one] at h
    refine 𝓜.one_sub_le_norm hk1 s (le_div_of_sq_le h hB₁0 ?_ hM0)
    linarith [Real.sqrt_nonneg B₂, Real.sqrt_nonneg B₃]
  -- the global bound
  have hfarint : (k : ℝ) * ∫ y in (𝓜.T x k '' ball 0 M)ᶜ, ‖s y‖ ^ 2 ∂V ≤ E := by
    simpa only [pow_one] using hsapp.2
  have htotal : (k : ℝ) * ∫ y, ‖s y‖ ^ 2 ∂V ≤ Real.exp 2 * 𝓜.C * (2 * E₀ + 2 * C₀) + E₀ := by
    have h := 𝓜.total_le hk1 hs (M := M) (by linarith) hR hbd hsapp hχ hf.continuous hχ01
      hfi.integrableOn
    refine h.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) hEle')
    exact add_le_add (by linarith) (by linarith [hWball M])
  have hsup : ∀ y, ‖s y‖ ≤ K := fun y ↦ by
    have h1 := norm_sq_le_of_total hsub hCs.le hk1 hs htotal y
    rw [← hB₃] at h1
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (h1.trans ?_)
    refine (Real.sq_sqrt hB₃0).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ 2)
    linarith [Real.sqrt_nonneg B₁, Real.sqrt_nonneg B₂]
  refine ⟨s, hs, hcentre, hsup, fun p hp hpx ↦ ?_⟩
  have h2 : ‖s p‖ ^ 2 ≤ B₂ / M ^ 2 := by
    refine 𝓜.norm_sq_le_of_ne hM hR (fun s w hw ↦ (hbd s w hw).1) hχ0 hzero hnearsum hB₁0
      (mul_nonneg hCf.le hE₀0) (fun hmem ↦ ?_) hp hpx
    have h := hfar4 k hk4 x {p} (fun a ha b hb hab ↦ absurd
        ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) hab)
      (fun q hq ↦ by rwa [Finset.mem_singleton.1 hq]) s hs
    rw [Finset.sum_singleton] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (hfarint.trans hEle) hCf.le).trans_eq ?_)
    rw [hE₀]; ring
  refine le_div_of_sq_le h2 hB₂0 ?_ hM0
  linarith [Real.sqrt_nonneg B₁, Real.sqrt_nonneg B₃]

end LocalModel

end FM
