/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Curvature
public import FeketeManifolds.Geometry.Big.Extend
public import FeketeManifolds.Dbar.Local
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# The two-step correction

For `Lᵏ ⊗ Aᵐ⁰` the gluing theorem gives a gain that does not grow with `k`. A section supported in
a small chart ball at a point where `L` is positive is corrected in two steps: first locally, with a
gain `1 / k`, and then globally.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle TauCeti
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n : ℕ}

/-- The Levi form is linear in the function. -/
theorem levi_add_mul {u v : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z)
    (hv : ContDiffAt ℝ 2 v z) (a b : ℝ) (w : Cn n) :
    levi (fun y ↦ a * u y + b * v y) z w = a * levi u z w + b * levi v z w := by
  have h1 : fderiv ℝ (fun y ↦ a * u y + b * v y) =ᶠ[𝓝 z]
      fun y ↦ a • fderiv ℝ u y + b • fderiv ℝ v y := by
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with y hy hy'
    have h1 := hy.differentiableAt two_ne_zero
    have h2 := hy'.differentiableAt two_ne_zero
    exact ((h1.hasFDerivAt.const_mul a).add (h2.hasFDerivAt.const_mul b)).fderiv
  have h2 : ∀ {f : Cn n → ℝ}, ContDiffAt ℝ 2 f z → DifferentiableAt ℝ (fderiv ℝ f) z :=
    fun hf ↦ (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h3 : ∀ x y, hess (fun y ↦ a * u y + b * v y) z x y =
      a * hess u z x y + b * hess v z x y := by
    intro x y
    have h4 := ((h2 hu).hasFDerivAt.const_smul a).add ((h2 hv).hasFDerivAt.const_smul b)
    rw [hess, h1.fderiv_eq]
    exact congrArg (fun T : Cn n →L[ℝ] Cn n →L[ℝ] ℝ ↦ T x y) h4.fderiv
  simp only [levi, h3]
  ring

/-- A positive Levi form is bounded below on compact sets. -/
theorem exists_le_levi {u : Cn n → ℝ} {O K : Set (Cn n)} (hO : IsOpen O) (hu : ContDiffOn ℝ ∞ u O)
    (hK : IsCompact K) (hKO : K ⊆ O) (hpos : ∀ z ∈ K, ∀ v, v ≠ 0 → 0 < levi u z v) :
    ∃ a : ℝ, 0 < a ∧ ∀ z ∈ K, ∀ v, a * ‖v‖ ^ 2 ≤ levi u z v := by
  have h2 : ContDiffOn ℝ 2 u O := hu.of_le (by exact WithTop.coe_le_coe.2 le_top)
  have h3 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) O :=
    (h2.fderiv_of_isOpen (m := 1) hO le_rfl).continuousOn_fderiv_of_isOpen hO le_rfl
  have hc : ContinuousOn (fun p : Cn n × Cn n ↦ levi u p.1 p.2) (K ×ˢ sphere 0 1) := by
    have h4 : ContinuousOn (fun p : Cn n × Cn n ↦ fderiv ℝ (fderiv ℝ u) p.1)
        (K ×ˢ sphere 0 1) :=
      h3.comp continuousOn_fst fun p hp ↦ hKO hp.1
    have h5 : ∀ f : Cn n × Cn n → Cn n, Continuous f → ContinuousOn
        (fun p : Cn n × Cn n ↦ fderiv ℝ (fderiv ℝ u) p.1 (f p) (f p)) (K ×ˢ sphere 0 1) :=
      fun f hf ↦ (h4.clm_apply hf.continuousOn).clm_apply hf.continuousOn
    exact ((h5 _ continuous_snd).add (h5 _ (continuous_snd.const_smul Complex.I))).div_const 4
  obtain ⟨a, ha, hle⟩ := (hK.prod (isCompact_sphere (0 : Cn n) 1)).exists_forall_le' (a := 0) hc
    fun p hp ↦ hpos p.1 hp.1 p.2 fun h ↦ by
      have := mem_sphere_zero_iff_norm.1 hp.2
      rw [h, norm_zero] at this
      exact zero_ne_one this
  refine ⟨a, ha, fun z hz v ↦ ?_⟩
  have hsm : ∀ (t : ℝ) (w : Cn n), levi u z (t • w) = t ^ 2 * levi u z w := by
    intro t w
    have : Complex.I • t • w = t • Complex.I • w := smul_comm _ _ _
    simp only [levi, hess, this, map_smul, smul_apply, smul_eq_mul]
    ring
  rcases eq_or_ne v 0 with rfl | hv
  · have := hsm 0 0
    simp only [smul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at this
    rw [this, norm_zero]
    simp
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have h1 := hle (z, ‖v‖⁻¹ • v) ⟨hz, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn]⟩
  have h2 := hsm ‖v‖ (‖v‖⁻¹ • v)
  rw [smul_inv_smul₀ hvn] at h2
  rw [h2, mul_comm]
  exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

variable {X : Type*} [MetricSpace X] [ChartedSpace (Cn n) X]

/-- The weight of a bundle is smooth in the charts. -/
theorem contDiffOn_weight [IsManifold 𝓘(ℝ, Cn n) ∞ X] (E : HermitianLineBundle n X) (i : E.ι)
    {e : OpenPartialHomeomorph X (Cn n)} (he : e ∈ atlas (Cn n) X) :
    ContDiffOn ℝ ∞ (E.φ i ∘ e.symm) (e.target ∩ e.symm ⁻¹' E.U i) := by
  have h : ContMDiffOn 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) ∞ e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)
  exact ((E.contMDiffOn_φ i).comp (h.mono inter_subset_left) inter_subset_right).contDiffOn

/-- The weight of `Lᵏ ⊗ Aᵐ` in the charts, and its Levi form. -/
theorem levi_weight [IsManifold 𝓘(ℝ, Cn n) ∞ X] (L A : HermitianLineBundle n X) (k m₀ : ℕ)
    (i : L.ι × A.ι) {e : OpenPartialHomeomorph X (Cn n)} (he : e ∈ atlas (Cn n) X) {z : Cn n}
    (hz : z ∈ e.target) (hL : e.symm z ∈ L.U i.1) (hA : e.symm z ∈ A.U i.2) (v : Cn n) :
    levi (((L.pow k).tensor (A.pow m₀)).φ i ∘ e.symm) z v =
      k * levi (L.φ i.1 ∘ e.symm) z v + m₀ * levi (A.φ i.2 ∘ e.symm) z v := by
  have h : ∀ (E : HermitianLineBundle n X) (j : E.ι), e.symm z ∈ E.U j →
      ContDiffAt ℝ 2 (E.φ j ∘ e.symm) z := fun E j hj ↦
    ((contDiffOn_weight E j he).contDiffAt ((e.isOpen_inter_preimage_symm
      (E.isOpen_U j)).mem_nhds ⟨hz, hj⟩)).of_le (by exact WithTop.coe_le_coe.2 le_top)
  exact levi_add_mul (h L i.1 hL) (h A i.2 hA) k m₀ v

variable [MeasurableSpace X] {V : Measure X}

/-- The changes of charts have bounded derivatives on the compact set where they are needed. -/
private theorem exists_fderiv_transition_le [IsManifold 𝓘(ℂ, Cn n) ∞ X] (𝒜 : GoodAtlas n X V)
    (j₀ j : Fin 𝒜.N) {Z : Set X} (hZ : IsCompact Z) (hZs : Z ⊆ (𝒜.e j₀).source) :
    ∃ T : ℝ, ∀ z ∈ closedBall (𝒜.c j) (3 * 𝒜.ρ), (𝒜.e j).symm z ∈ Z →
      ‖fderiv ℂ (𝒜.e j₀ ∘ (𝒜.e j).symm) z‖ ≤ T ∧
        DifferentiableAt ℂ (𝒜.e j₀ ∘ (𝒜.e j).symm) z := by
  set e := 𝒜.e j₀
  set f := 𝒜.e j
  have h34 : closedBall (𝒜.c j) (3 * 𝒜.ρ) ⊆ closedBall (𝒜.c j) (4 * 𝒜.ρ) :=
    closedBall_subset_closedBall (by linarith [𝒜.ρ_pos])
  have : IsManifold 𝓘(ℂ, Cn n) 1 X := IsManifold.of_le (n := ∞) (by simp)
  have ho : IsOpen (f.target ∩ f.symm ⁻¹' e.source) := f.isOpen_inter_preimage_symm e.open_source
  have hd : DifferentiableOn ℂ (e ∘ f.symm) (f.target ∩ f.symm ⁻¹' e.source) := by
    rw [← mdifferentiableOn_iff_differentiableOn]
    exact (mdifferentiableOn_atlas (𝒜.mem_atlas j₀)).comp
      ((mdifferentiableOn_atlas_symm (𝒜.mem_atlas j)).mono inter_subset_left)
      inter_subset_right
  have hc : ContinuousOn (fderiv ℂ (e ∘ f.symm)) (f.target ∩ f.symm ⁻¹' e.source) :=
    ((hd.analyticOnNhd_of_finiteDimensional ho).contDiffOn
      ho.uniqueDiffOn (n := 1)).continuousOn_fderiv_of_isOpen ho le_rfl
  set S := closedBall (𝒜.c j) (3 * 𝒜.ρ) ∩ f.symm ⁻¹' Z
  have hS : IsCompact S := (isCompact_closedBall _ _).of_isClosed_subset
    ((f.continuousOn_symm.mono (h34.trans (𝒜.closedBall_subset j))).preimage_isClosed_of_isClosed
      isClosed_closedBall hZ.isClosed) inter_subset_left
  have hSsub : S ⊆ f.target ∩ f.symm ⁻¹' e.source := fun z hz ↦
    ⟨𝒜.closedBall_subset j (h34 hz.1), hZs hz.2⟩
  obtain ⟨T, hT⟩ := hS.exists_bound_of_continuousOn (hc.mono hSsub)
  exact ⟨T, fun z hz hzZ ↦ ⟨hT z ⟨hz, hzZ⟩, hd.differentiableAt (ho.mem_nhds (hSsub ⟨hz, hzZ⟩))⟩⟩

/-- The chain rule for `∂̄` with a holomorphic inner map, as a bound. -/
private theorem norm_conjWirtingerDeriv_comp_le_of_norm_le {τ : Cn n → Cn n} {u : Cn n → ℂ}
    {z : Cn n}
    {T : ℝ} (hτ : DifferentiableAt ℂ τ z) (hu : DifferentiableAt ℝ u (τ z))
    (hT : ‖fderiv ℂ τ z‖ ≤ T) :
    ‖conjWirtingerDeriv (fun w ↦ u (τ w)) z‖ ≤ T * ‖conjWirtingerDeriv u (τ z)‖ := by
  have hT0 : 0 ≤ T := (norm_nonneg _).trans hT
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hc : conjWirtingerDeriv (fun w ↦ u (τ w)) z v =
      conjWirtingerDeriv u (τ z) (fderiv ℂ τ z v) := by
    have hD : fderiv ℝ (fun w ↦ u (τ w)) z =
        (fderiv ℝ u (τ z)).comp ((fderiv ℂ τ z).restrictScalars ℝ) := by
      rw [← hτ.fderiv_restrictScalars ℝ]
      exact fderiv_comp z hu (hτ.restrictScalars ℝ)
    simp only [conjWirtingerDeriv_apply, hD, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', map_smul]
  rw [hc]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [mul_comm T, mul_assoc]
  exact mul_le_mul_of_nonneg_left (((fderiv ℂ τ z).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hT (norm_nonneg _))) (norm_nonneg _)

omit [MeasurableSpace X] in
/-- The pointwise `∂̄`-energy of a section supported in a chart, seen in another chart. -/
private theorem norm_sq_dbar_extSection_le [IsManifold 𝓘(ℂ, Cn n) ∞ X]
    {E : HermitianLineBundle n X} {i i₀ : E.ι} {e f : OpenPartialHomeomorph X (Cn n)}
    {K : Set (Cn n)} {u : Cn n → ℂ} (hfit : Fitting E i₀ e K)
    (hf : f ∈ atlas (Cn n) X) (hu : ContDiff ℝ ∞ u) (huK : tsupport u ⊆ K) {z : Cn n} {T : ℝ}
    (hzt : z ∈ f.target) (hyU : f.symm z ∈ E.U i) [Decidable (f.symm z ∈ e.source)]
    (hT : f.symm z ∈ e.symm '' K →
      ‖fderiv ℂ (e ∘ f.symm) z‖ ≤ T ∧ DifferentiableAt ℂ (e ∘ f.symm) z) :
    ‖conjWirtingerDeriv (extSection E i₀ e u i ∘ f.symm) z‖ ^ 2 *
        Real.exp (-E.φ i (f.symm z)) ≤
      T ^ 2 * if f.symm z ∈ e.source then
        ‖conjWirtingerDeriv u (e (f.symm z))‖ ^ 2 * Real.exp (-E.φ i₀ (f.symm z)) else 0 := by
  classical
  by_cases hyK : f.symm z ∈ e.symm '' K
  swap
  · have h0 : extSection E i₀ e u i ∘ f.symm =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [(f.continuousAt_symm hzt).preimage_mem_nhds
        (hfit.eventually_zero huK hyK)] with w hw
      simp only [extSection, Function.comp_apply]
      split_ifs with h'
      · rw [hw h'.2.2, mul_zero]
      · rfl
    rw [h0.conjWirtingerDeriv_eq, (differentiableAt_const (0 : ℂ)).conjWirtingerDeriv_eq_zero,
      norm_zero, zero_pow two_ne_zero, zero_mul]
    refine mul_nonneg (sq_nonneg _) ?_
    split_ifs <;> positivity
  have hys : f.symm z ∈ e.source ∧ f.symm z ∈ E.U i₀ := by
    obtain ⟨w, hw, hwy⟩ := hyK
    rw [← hwy]
    exact ⟨e.map_target (hfit.subset hw), hfit.mem_U w hw⟩
  obtain ⟨hys, hyU0⟩ := hys
  obtain ⟨hTle, hτd⟩ := hT hyK
  set g : Cn n → ℂ := E.g i i₀ ∘ f.symm
  have hUo : IsOpen (E.U i ∩ E.U i₀ ∩ e.source) :=
    ((E.isOpen_U _).inter (E.isOpen_U _)).inter e.open_source
  have heq : extSection E i₀ e u i ∘ f.symm =ᶠ[𝓝 z] fun w ↦ g w • u ((e ∘ f.symm) w) := by
    have : f.symm ⁻¹' (E.U i ∩ E.U i₀ ∩ e.source) ∈ 𝓝 z :=
      (f.continuousAt_symm hzt).preimage_mem_nhds (hUo.mem_nhds ⟨⟨hyU, hyU0⟩, hys⟩)
    filter_upwards [this] with w hw
    simp only [extSection, Function.comp_apply]
    rw [ite_eq_left ⟨hw.1.1, hw.1.2, hw.2⟩]
    rfl
  have hgd : DifferentiableAt ℂ g z := by
    have ho : IsOpen (f.target ∩ f.symm ⁻¹' (E.U i ∩ E.U i₀)) :=
      f.isOpen_inter_preimage_symm ((E.isOpen_U _).inter (E.isOpen_U _))
    exact (differentiableOn_comp_symm (E.mdifferentiableOn_g i i₀) hf).differentiableAt
      (ho.mem_nhds ⟨hzt, hyU, hyU0⟩)
  have hud : DifferentiableAt ℝ u ((e ∘ f.symm) z) := hu.contDiffAt.differentiableAt (by simp)
  have huτ : DifferentiableAt ℝ (fun w ↦ u ((e ∘ f.symm) w)) z :=
    hud.comp z (hτd.restrictScalars ℝ)
  have hchain := norm_conjWirtingerDeriv_comp_le_of_norm_le hτd hud hTle
  have hnorm : ‖conjWirtingerDeriv (extSection E i₀ e u i ∘ f.symm) z‖ ≤
      ‖g z‖ * (T * ‖conjWirtingerDeriv u ((e ∘ f.symm) z)‖) := by
    rw [heq.conjWirtingerDeriv_eq]
    have hT0 : 0 ≤ T := (norm_nonneg _).trans hTle
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [conjWirtingerDeriv_smul_apply (hgd.restrictScalars ℝ) huτ,
      hgd.conjWirtingerDeriv_eq_zero, zero_apply, zero_smul, add_zero, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hchain (norm_nonneg _))) (norm_nonneg _)
  have hgφ : ‖g z‖ ^ 2 * Real.exp (-E.φ i (f.symm z)) = Real.exp (-E.φ i₀ (f.symm z)) := by
    have h1 : ‖g z‖ ^ 2 = Real.exp (E.φ i (f.symm z) - E.φ i₀ (f.symm z)) := by
      rw [E.φ_sub _ _ _ ⟨hyU, hyU0⟩, Real.exp_log]
      · rfl
      exact pow_pos (norm_pos_iff.2 (E.g_ne_zero ⟨hyU, hyU0⟩)) 2
    rw [h1, ← Real.exp_add]
    ring_nf
  rw [ite_eq_left hys]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
    (Real.exp_nonneg _)).trans_eq ?_
  rw [← hgφ]
  simp only [Function.comp_apply]
  ring

/-- In a chart of a good atlas, a Euclidean integral is controlled by the integral on `X`. -/
theorem setIntegral_comp_chart_le [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V]
    (𝒜 : GoodAtlas n X V) (j : Fin 𝒜.N) {a : Cn n} {t : ℝ}
    (hat : ball a t ⊆ closedBall (𝒜.c j) (4 * 𝒜.ρ)) {H : X → ℝ} (hH : Continuous H)
    (hH0 : ∀ x, 0 ≤ H x) :
    ∫ z in ball a t, H ((𝒜.e j).symm z) ≤ 𝒜.A * ∫ x, H x ∂V := by
  have hA : 0 < 𝒜.A := zero_lt_one.trans_le 𝒜.one_le_A
  have hHf : ContinuousOn (fun z ↦ H ((𝒜.e j).symm z)) (closedBall (𝒜.c j) (4 * 𝒜.ρ)) :=
    hH.comp_continuousOn ((𝒜.e j).continuousOn_symm.mono (𝒜.closedBall_subset j))
  have hHfi : IntegrableOn (fun z ↦ H ((𝒜.e j).symm z)) (ball a t) :=
    (hHf.integrableOn_compact (isCompact_closedBall _ _)).mono_set hat
  have h2 : ∫ z in ball a t, H ((𝒜.e j).symm z) ≤
      𝒜.A * ∫ x in (𝒜.e j).symm '' ball a t, H x ∂V := by
    rw [setIntegral_image_symm 𝒜 j hat hH, ← integral_const_mul]
    have hw : IntegrableOn (fun z ↦ 𝒜.w j z * H ((𝒜.e j).symm z)) (ball a t) :=
      ((((𝒜.contDiffOn_w j).continuousOn.mono (𝒜.closedBall_subset j)).mul
        hHf).integrableOn_compact (isCompact_closedBall _ _)).mono_set hat
    refine setIntegral_mono_on hHfi (hw.const_mul _) measurableSet_ball fun z hz ↦ ?_
    rw [← mul_assoc]
    refine le_mul_of_one_le_left (hH0 _) ?_
    have := mul_le_mul_of_nonneg_left (𝒜.w_mem j z (hat hz)).1 hA.le
    rwa [mul_inv_cancel₀ hA.ne'] at this
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ hA.le)
  exact setIntegral_le_integral (hH.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace H)) (Eventually.of_forall hH0)

/-- A function on `X` supported in a chart ball has its integral controlled by the Euclidean
integral in the chart. -/
theorem integral_le_of_chart [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V]
    (𝒜 : GoodAtlas n X V) (j : Fin 𝒜.N) {a : Cn n} {t : ℝ}
    (hat : ball a t ⊆ closedBall (𝒜.c j) (4 * 𝒜.ρ)) {H : X → ℝ} (hH : Continuous H)
    (hH0 : ∀ x, 0 ≤ H x) (hsupp : ∀ x ∉ (𝒜.e j).symm '' ball a t, H x = 0) {F : Cn n → ℝ}
    (hF : ∀ z ∈ ball a t, H ((𝒜.e j).symm z) = F z) :
    ∫ x, H x ∂V ≤ 𝒜.A * ∫ z in ball a t, F z := by
  have hA : 0 < 𝒜.A := zero_lt_one.trans_le 𝒜.one_le_A
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    setIntegral_image_symm 𝒜 j hat hH, ← integral_const_mul]
  have hint : IntegrableOn (fun z ↦ H ((𝒜.e j).symm z)) (ball a t) :=
    ((hH.comp_continuousOn ((𝒜.e j).continuousOn_symm.mono (𝒜.closedBall_subset j))
      ).integrableOn_compact (isCompact_closedBall _ _)).mono_set hat
  have hbound : ∀ z ∈ ball a t, 0 ≤ 𝒜.w j z ∧ 𝒜.w j z ≤ 𝒜.A := fun z hz ↦
    ⟨(inv_nonneg.2 hA.le).trans (𝒜.w_mem j z (hat hz)).1, (𝒜.w_mem j z (hat hz)).2⟩
  refine integral_mono_of_nonneg ?_ ?_ ?_
  · exact ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦
      mul_nonneg (hbound z hz).1 (hH0 _)
  · exact (hint.congr_fun hF measurableSet_ball).const_mul _
  · refine ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_
    change 𝒜.w j z * H ((𝒜.e j).symm z) ≤ _
    rw [hF z hz]
    exact mul_le_mul_of_nonneg_right (hbound z hz).2 (hF z hz ▸ hH0 _)

/-- The `∂̄`-energy of a section supported in a chart. -/
theorem exists_energy_le [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X]
    [IsManifold 𝓘(ℝ, Cn n) ∞ X] [BorelSpace X] [IsFiniteMeasure V] (𝒜 : GoodAtlas n X V)
    (j₀ : Fin 𝒜.N) {c₁ : Cn n} {t : ℝ} (hat : ball c₁ t ⊆ closedBall (𝒜.c j₀) (4 * 𝒜.ρ))
    {K : Set (Cn n)} (hK : IsCompact K) (hKt : K ⊆ ball c₁ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : HermitianLineBundle n X) (i : Fin 𝒜.N → E.ι) (i₀ : E.ι),
      (∀ j, (𝒜.e j).symm '' closedBall (𝒜.c j) (4 * 𝒜.ρ) ⊆ E.U (i j)) →
      Fitting E i₀ (𝒜.e j₀) K → ∀ u : Cn n → ℂ, ContDiff ℝ ∞ u → tsupport u ⊆ K →
        𝒜.energy E i (extSection E i₀ (𝒜.e j₀) u) ≤
          C * ∫ z in ball c₁ t, ‖conjWirtingerDeriv u z‖ ^ 2 *
            Real.exp (-E.φ i₀ ((𝒜.e j₀).symm z)) := by
  classical
  set e := 𝒜.e j₀
  have hKe : K ⊆ e.target := hKt.trans (hat.trans (𝒜.closedBall_subset j₀))
  have hA : 0 < 𝒜.A := zero_lt_one.trans_le 𝒜.one_le_A
  have h34 : ∀ j, closedBall (𝒜.c j) (3 * 𝒜.ρ) ⊆ closedBall (𝒜.c j) (4 * 𝒜.ρ) := fun j ↦
    closedBall_subset_closedBall (by linarith [𝒜.ρ_pos])
  have hKX : IsCompact (e.symm '' K) := hK.image_of_continuousOn (e.continuousOn_symm.mono hKe)
  have hKs : e.symm '' K ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hKe hz)
  -- the changes of charts have bounded derivatives
  have hT := fun j ↦ exists_fderiv_transition_le 𝒜 j₀ j hKX hKs
  choose T hT using hT
  refine ⟨∑ j, T j ^ 2 * 𝒜.A ^ 2, Finset.sum_nonneg fun j _ ↦ by positivity,
    fun E i i₀ hi hfit u hu huK ↦ ?_⟩
  set H : X → ℝ := fun x ↦ if x ∈ e.source then
    ‖conjWirtingerDeriv u (e x)‖ ^ 2 * Real.exp (-E.φ i₀ x) else 0 with hH
  have hHc : Continuous H := by
    refine continuous_extWeight hfit (f := fun z ↦ ‖conjWirtingerDeriv u z‖ ^ 2) ?_ ?_
    · have hu2 : ContDiff ℝ 2 u := hu.of_le (by exact WithTop.coe_le_coe.2 le_top)
      exact (hu2.of_le one_le_two).continuous_conjWirtingerDeriv.norm.pow 2
    · refine (closure_minimal (fun z hz ↦ ?_) (isClosed_tsupport u)).trans huK
      refine tsupport_conjWirtingerDeriv_subset u (subset_tsupport _ fun h0 ↦ hz ?_)
      simp [h0]
  have hH0 : ∀ x, 0 ≤ H x := fun x ↦ by
    simp only [hH]
    split_ifs <;> positivity
  have hHK : ∀ x, x ∉ e.symm '' K → H x = 0 := fun x hx ↦ by
    simp only [hH]
    split_ifs with hxs
    swap
    · rfl
    have : conjWirtingerDeriv u (e x) = 0 :=
      conjWirtingerDeriv_of_notMem_tsupport fun h ↦ hx ⟨e x, huK h, e.left_inv hxs⟩
    simp [this]
  -- the integral of `H` over `X`
  have hHint : ∫ x, H x ∂V ≤ 𝒜.A * ∫ z in ball c₁ t, ‖conjWirtingerDeriv u z‖ ^ 2 *
      Real.exp (-E.φ i₀ (e.symm z)) := by
    refine integral_le_of_chart 𝒜 j₀ hat hHc hH0 (fun x hx ↦ hHK x fun h ↦ ?_) fun z hz ↦ ?_
    · exact hx (image_mono hKt h)
    · have htar : ball c₁ t ⊆ e.target := hat.trans (𝒜.closedBall_subset j₀)
      simp only [hH]
      rw [ite_eq_left (e.map_target (htar hz)), e.right_inv (htar hz)]
  -- the energy in each chart
  rw [GoodAtlas.energy, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  set f := 𝒜.e j
  have hsub3 : ball (𝒜.c j) (3 * 𝒜.ρ) ⊆ closedBall (𝒜.c j) (4 * 𝒜.ρ) :=
    ball_subset_closedBall.trans (h34 j)
  have hpt : ∀ z ∈ ball (𝒜.c j) (3 * 𝒜.ρ),
      ‖conjWirtingerDeriv (extSection E i₀ e u (i j) ∘ f.symm) z‖ ^ 2 *
        Real.exp (-E.φ (i j) (f.symm z)) ≤ T j ^ 2 * H (f.symm z) := by
    intro z hz
    have hz4 := hsub3 hz
    exact norm_sq_dbar_extSection_le hfit (𝒜.mem_atlas j) hu huK
      (𝒜.closedBall_subset j hz4) (hi j ⟨z, hz4, rfl⟩) fun h ↦
        hT j z (ball_subset_closedBall hz) h
  have hHf : ContinuousOn (fun z ↦ H (f.symm z)) (closedBall (𝒜.c j) (4 * 𝒜.ρ)) :=
    hHc.comp_continuousOn (f.continuousOn_symm.mono (𝒜.closedBall_subset j))
  have hHfi : IntegrableOn (fun z ↦ H (f.symm z)) (ball (𝒜.c j) (3 * 𝒜.ρ)) :=
    (hHf.integrableOn_compact (isCompact_closedBall _ _)).mono_set hsub3
  have h1 : ∫ z in ball (𝒜.c j) (3 * 𝒜.ρ), H (f.symm z) ≤ 𝒜.A * ∫ x, H x ∂V :=
    setIntegral_comp_chart_le 𝒜 j hsub3 hHc hH0
  refine (integral_mono_of_nonneg (Eventually.of_forall fun z ↦ by positivity)
    (hHfi.const_mul (T j ^ 2)) (ae_restrict_of_forall_mem measurableSet_ball hpt)).trans ?_
  rw [integral_const_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h1.trans ?_) (sq_nonneg _)
  rw [sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left hHint hA.le

end FM
