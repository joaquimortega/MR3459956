/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Isotropic.Factor

/-!
# The distance in the normal coordinates

Near `0` the distance between `T₀ x z` and `T₀ x z'` is `a ‖z - z'‖`, up to the oscillation of the
conformal factor: the upper bound is obtained with the image of a segment; for the lower bound a
short path stays in the image of a ball, where it is lifted.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM.Isotropic

variable {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Cn 1) X]
  [IsManifold 𝓘(ℂ, Cn 1) ∞ X]
  [IsManifold 𝓘(ℝ, Cn 1) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn 1) ∞ (Cn 1) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn 1) X] [MeasurableSpace X] [BorelSpace X] {V : Measure X}

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

omit [CompactSpace X] [IsRiemannianManifold 𝓘(ℝ, Cn 1) X] [MeasurableSpace X] [BorelSpace X]
  [IsManifold 𝓘(ℝ, Cn 1) ∞ X] [IsManifold 𝓘(ℂ, Cn 1) ∞ X] [ChartedSpace (Cn 1) X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn 1) ∞ (Cn 1) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)]
  [MetricSpace X] in
/-- A function `ℂ → ℂ` that is holomorphic near `t₀`, with nonzero derivative, has a local inverse
that is continuously differentiable as a real function. -/
theorem exists_local_inverse {h : ℂ → ℂ} {t₀ : ℂ} (hh : ContDiffAt ℂ 1 h t₀)
    (hd : deriv h t₀ ≠ 0) :
    ∃ g : ℂ → ℂ, ContDiffAt ℝ 1 g (h t₀) ∧ ∀ᶠ t in 𝓝 t₀, g (h t) = t := by
  have h1 : HasDerivAt h (deriv h t₀) t₀ := (hh.differentiableAt one_ne_zero).hasDerivAt
  have h2 := h1.hasFDerivAt_equiv hd
  refine ⟨hh.localInverse h2 one_ne_zero, (hh.to_localInverse h2 one_ne_zero).restrict_scalars ℝ,
    ?_⟩
  exact (hh.hasStrictFDerivAt h2 one_ne_zero).eventually_left_inverse

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ, Cn 1) ∞ X]
  [IsManifold 𝓘(ℝ, Cn 1) ∞ X] [IsRiemannianManifold 𝓘(ℝ, Cn 1) X]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn 1) ∞ (Cn 1) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)] in
/-- A holomorphic map from a ball into a hermitian manifold multiplies the length of the velocity
of a curve by its conformal factor. -/
theorem enorm_mfderiv_comp (hH : IsHermitianMetric 1 X) {f : Cn 1 → X} {b : ℝ → ℂ}
    {s : ℝ} {γ : ℝ → X} (hγ : γ =ᶠ[𝓝 s] fun t ↦ f (b t • e₁))
    (hf : MDifferentiableAt 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) f (b s • e₁))
    (hb : DifferentiableAt ℝ b s) :
    ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, Cn 1) γ s 1‖ₑ =
      ENNReal.ofReal (confFactor f (b s • e₁) * ‖deriv b s‖) := by
  have hfr : MDifferentiableAt 𝓘(ℝ, Cn 1) 𝓘(ℝ, Cn 1) f (b s • e₁) :=
    mdifferentiableAt_real hf
  have hβ : HasFDerivAt (fun t ↦ b t • e₁)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv b s)).smulRight e₁) s :=
    hb.hasDerivAt.hasFDerivAt.smul_const e₁
  have hcomp := hfr.hasMFDerivAt.comp s (hasMFDerivAt_iff_hasFDerivAt.2 hβ)
  have hγ' : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, Cn 1) γ s _ := hcomp.congr_of_eventuallyEq hγ
  have hpt : γ s = f (b s • e₁) := hγ.eq_of_nhds
  rw [hγ'.mfderiv]
  set D : Cn 1 →L[ℂ] Cn 1 := mfderiv 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) f (b s • e₁)
  have hreal (w : Cn 1) : (show Cn 1 from
      mfderiv 𝓘(ℝ, Cn 1) 𝓘(ℝ, Cn 1) f (b s • e₁) w) = D w := mfderiv_real_eq hf w
  have hv : (show Cn 1 from mfderiv 𝓘(ℝ, Cn 1) 𝓘(ℝ, Cn 1) f (b s • e₁)
      (((1 : ℝ) • deriv b s) • e₁)) = deriv b s • D e₁ := by
    rw [hreal, one_smul, map_smul]
  rw [← ofReal_norm]
  congr 1
  change nrm (γ s) (show Cn 1 from mfderiv 𝓘(ℝ, Cn 1) 𝓘(ℝ, Cn 1) f (b s • e₁)
    (((1 : ℝ) • deriv b s) • e₁)) = _
  rw [hpt, hv, nrm, norm_complex_smul hH, mul_comm, confFactor]
  change _ = ‖(show TangentSpace 𝓘(ℝ, Cn 1) (f (b s • e₁)) from
    (show Cn 1 from mfderiv 𝓘(ℝ, Cn 1) 𝓘(ℝ, Cn 1) f (b s • e₁) e₁))‖ * ‖deriv b s‖
  rw [hreal]

omit [CompactSpace X]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn 1) ∞ (Cn 1) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)]
  [MeasurableSpace X] [BorelSpace X] in
/-- The upper bound of the distance, by the image of a segment. -/
theorem dist_le_mul_of_confFactor_le (hH : IsHermitianMetric 1 X)
    {e : OpenPartialHomeomorph X (Cn 1)} (he : e ∈ atlas (Cn 1) X) {T : Cn 1 → X} {δ K : ℝ}
    (hf : ∀ z ∈ ball (0 : Cn 1) δ, MDifferentiableAt 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) T z)
    (hfe : ∀ z ∈ ball (0 : Cn 1) δ, T z ∈ e.source) (hK : 0 ≤ K)
    (hμ : ∀ z ∈ ball (0 : Cn 1) δ, confFactor T z ≤ K)
    {z z' : Cn 1} (hz : z ∈ ball (0 : Cn 1) δ) (hz' : z' ∈ ball (0 : Cn 1) δ) :
    dist (T z) (T z') ≤ K * dist z z' := by
  set h := coord e T
  have hd : DifferentiableOn ℂ h (ball 0 δ) := differentiableOn_coord he hf hfe
  have hTh (w : ℂ) (hw : w ∈ ball (0 : ℂ) δ) : T (w • e₁) = e.symm (h w • e₁) := by
    have h1 := symm_coord (f := T) (z := w • e₁) (hfe _ (smul_e₁_mem_ball hw))
    have h2 : (w • e₁ : Cn 1) 0 = w := by simp
    rw [h2] at h1
    exact h1.symm
  set b : ℝ → ℂ := fun s ↦ AffineMap.lineMap (z 0) (z' 0) s with hb
  have hbmem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : b s ∈ ball (0 : ℂ) δ :=
    (convex_ball (0 : ℂ) δ).lineMap_mem (apply_zero_mem_ball hz) (apply_zero_mem_ball hz') hs
  have hbd (s : ℝ) : HasDerivAt b (z' 0 - z 0) s := AffineMap.hasDerivAt_lineMap
  have hbs : ContDiff ℝ 1 b := by
    have : b = fun s : ℝ ↦ s • (z' 0 - z 0) + z 0 := by
      funext s; simp [hb, AffineMap.lineMap_apply_module']
    rw [this]
    exact (contDiff_id.smul contDiff_const).add contDiff_const
  set γ : ℝ → X := fun s ↦ T (b s • e₁) with hγ
  have hγs : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, Cn 1) 1 γ (Icc 0 1) := by
    have hsm : ContMDiffOn 𝓘(ℝ, Cn 1) 𝓘(ℝ, Cn 1) 1 e.symm e.target :=
      (contMDiffOn_symm_of_mem_maximalAtlas (n := ∞)
        (IsManifold.subset_maximalAtlas he)).of_le (by exact_mod_cast le_top)
    have hhs : ContDiffOn ℝ 1 h (ball 0 δ) :=
      (hd.contDiffOn isOpen_ball).restrict_scalars ℝ
    have hH1 : ContDiffOn ℝ 1 (fun s ↦ h (b s) • e₁) (Icc 0 1) :=
      (hhs.comp hbs.contDiffOn fun s hs ↦ hbmem s hs).smul
        contDiffOn_const
    refine (hsm.comp hH1.contMDiffOn fun s hs ↦ ?_).congr fun s hs ↦
      hTh _ (hbmem s hs)
    have hbs' := hbmem s hs
    change coord e T (b s) • e₁ ∈ e.target
    rw [coord, smul_e₁_self]
    exact e.map_source (hfe _ (smul_e₁_mem_ball hbs'))
  have h0 : γ 0 = T z := by simp [hγ, hb, smul_e₁_self]
  have h1 : γ 1 = T z' := by simp [hγ, hb, smul_e₁_self]
  have hle : edist (T z) (T z') ≤ ENNReal.ofReal (K * dist z z') := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, Cn 1))]
    refine (Manifold.riemannianEDist_le_pathELength hγs h0 h1 zero_le_one).trans ?_
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
    refine (setLIntegral_mono (g := fun _ ↦ ENNReal.ofReal (K * dist z z'))
      measurable_const fun s hs ↦ ?_).trans_eq (by simp)
    have hbt := hbmem s (Ioo_subset_Icc_self hs)
    have hbδ := smul_e₁_mem_ball hbt
    rw [enorm_mfderiv_comp hH (EventuallyEq.of_eq hγ) (hf _ hbδ) (hbd s).differentiableAt,
      (hbd s).deriv]
    have hn : ‖z' 0 - z 0‖ = dist z z' := by
      rw [dist_comm, dist_eq_norm, ← norm_apply_zero (z' - z)]
      rfl
    rw [hn]
    gcongr
    exact hμ _ hbδ
  rw [edist_dist] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK dist_nonneg)).1 hle

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn 1) ∞ X] [IsManifold 𝓘(ℝ, Cn 1) ∞ X]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn 1) ∞ (Cn 1) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)]
  [BorelSpace X] in
/-- A short path between the images of two points near `0` stays in the image of a ball. -/
theorem exists_preimage_of_pathELength_lt {S : SectionSystem X} (𝓜 : LocalModel S V 1 univ)
    (x : X) {δ t τ : ℝ} (hδr : δ ≤ 𝓜.r₀) (ht0 : 0 < t) (htC : 8 * 𝓜.C ^ 2 * t = δ)
    (hτ0 : 0 < τ) (hτ : τ ≤ 𝓜.C * t) {z z' : Cn 1} (hz : z ∈ ball (0 : Cn 1) t)
    (hz' : z' ∈ ball (0 : Cn 1) t) {γ : ℝ → X} (h0 : γ 0 = 𝓜.T₀ x z)
    (hγs : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, Cn 1) 1 γ (Icc 0 1))
    (hlen : Manifold.pathELength 𝓘(ℝ, Cn 1) γ 0 1 <
      ENNReal.ofReal (dist (𝓜.T₀ x z) (𝓜.T₀ x z') + τ))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ∃ w ∈ ball (0 : Cn 1) δ, 𝓜.T₀ x w = γ s := by
  have hC1 := 𝓜.one_le_C
  have hC : (0 : ℝ) < 𝓜.C := one_pos.trans_le hC1
  set C := 𝓜.C
  have htδ : t ≤ δ := by
    have : 1 ≤ 8 * C ^ 2 := by nlinarith
    nlinarith
  have h0r : (0 : Cn 1) ∈ ball (0 : Cn 1) 𝓜.r₀ := mem_ball_self 𝓜.r₀_pos
  have hT0 : 𝓜.T₀ x 0 = x := 𝓜.T_zero x (mem_univ x)
  have hd0 (w : Cn 1) (hw : w ∈ ball (0 : Cn 1) t) : dist x (𝓜.T₀ x w) ≤ C * t := by
    have h1 := 𝓜.dist_le x (mem_univ x) 0 h0r w (ball_subset_ball (htδ.trans hδr) hw)
    rw [hT0, dist_zero_left] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hw).le hC.le)
  have h2 : edist (𝓜.T₀ x z) (γ s) <
      ENNReal.ofReal (dist (𝓜.T₀ x z) (𝓜.T₀ x z') + τ) := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, Cn 1))]
    refine lt_of_le_of_lt ?_ ((Manifold.pathELength_mono le_rfl hs.2).trans_lt hlen)
    exact Manifold.riemannianEDist_le_pathELength (hγs.mono (Icc_subset_Icc_right hs.2)) h0
      rfl hs.1
  rw [edist_dist] at h2
  have h3 := (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos dist_nonneg hτ0)).1 h2
  have h4 : dist (𝓜.T₀ x z) (𝓜.T₀ x z') ≤ 2 * (C * t) := by
    have := dist_triangle_left (𝓜.T₀ x z) (𝓜.T₀ x z') x
    linarith [hd0 z hz, hd0 z' hz']
  have h5 : dist x (γ s) < 4 * (C * t) := by
    have := dist_triangle x (𝓜.T₀ x z) (γ s)
    linarith [hd0 z hz]
  have h6 : 4 * (C * t) < 𝓜.r₀ / C := by
    rw [lt_div_iff₀ hC]
    have : 0 < C ^ 2 * t := by positivity
    nlinarith
  obtain ⟨w, hw, hws⟩ := 𝓜.surj x (mem_univ x) (γ s) (h5.trans h6)
  refine ⟨w, ?_, hws⟩
  have h7 := 𝓜.le_dist x (mem_univ x) w hw 0 h0r
  rw [hws, hT0, dist_zero_right, dist_comm] at h7
  rw [mem_ball_zero_iff]
  have h8 : C * dist x (γ s) ≤ C * (4 * (C * t)) := mul_le_mul_of_nonneg_left h5.le hC.le
  have : 0 < C ^ 2 * t := by positivity
  nlinarith

omit [CompactSpace X] [IsRiemannianManifold 𝓘(ℝ, Cn 1) X]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn 1) ∞ (Cn 1) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)]
  [MeasurableSpace X] [BorelSpace X] in
/-- A continuous lift of a `C¹` path through a conformal map is `C¹`. -/
theorem contDiffOn_lift (hH : IsHermitianMetric 1 X)
    {e : OpenPartialHomeomorph X (Cn 1)} (he : e ∈ atlas (Cn 1) X) {T : Cn 1 → X} {δ : ℝ}
    (hf : ∀ z ∈ ball (0 : Cn 1) δ, MDifferentiableAt 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) T z)
    (hfe : ∀ z ∈ ball (0 : Cn 1) δ, T z ∈ e.source)
    (hμ : ∀ z ∈ ball (0 : Cn 1) δ, 0 < confFactor T z) {γ : ℝ → X}
    (hγs : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, Cn 1) 1 γ (Icc 0 1)) {b : ℝ → ℂ}
    (hbc : ContinuousOn b (Icc 0 1)) (hbm : ∀ s ∈ Icc (0 : ℝ) 1, b s ∈ ball (0 : ℂ) δ)
    (hbT : ∀ s ∈ Icc (0 : ℝ) 1, T (b s • e₁) = γ s) : ContDiffOn ℝ 1 b (Icc 0 1) := by
  set h := coord e T with hh
  have hd : DifferentiableOn ℂ h (ball 0 δ) := differentiableOn_coord he hf hfe
  have hhb (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : h (b s) = e (γ s) 0 := by
    rw [hh, coord, hbT s hs]
  intro s hs
  have hbs := hbm s hs
  have hbδ := smul_e₁_mem_ball hbs
  have hd' : deriv h (b s) ≠ 0 := by
    intro h0'
    have h2 : confFactor T (b s • e₁) = 0 := by
      have h3 : (b s • e₁ : Cn 1) 0 = b s := by simp
      rw [confFactor, nrm_mfderiv_eq hH he hf hfe hbδ, h3, ← hh, h0', norm_zero, mul_zero,
        zero_mul]
    exact (hμ _ hbδ).ne' h2
  obtain ⟨g, hg, hgh⟩ := exists_local_inverse
    ((hd.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hbs)) hd'
  have heγ : ContDiffWithinAt ℝ 1 (fun s' ↦ e (γ s') 0) (Icc 0 1) s := by
    have hem : ContMDiffOn 𝓘(ℝ, Cn 1) 𝓘(ℝ, Cn 1) 1 e e.source :=
      (contMDiffOn_of_mem_maximalAtlas (n := ∞)
        (IsManifold.subset_maximalAtlas he)).of_le (by exact_mod_cast le_top)
    have hγe : γ s ∈ e.source := hbT s hs ▸ hfe _ hbδ
    have h2 := (hem.contMDiffAt (e.open_source.mem_nhds hγe)).comp_contMDiffWithinAt s
      (hγs s hs)
    exact (EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).contDiff.restrict_scalars ℝ
      |>.comp_contDiffWithinAt h2.contDiffWithinAt
  have h2 : ContDiffWithinAt ℝ 1 (fun s' ↦ g (e (γ s') 0)) (Icc 0 1) s := by
    rw [hhb s hs] at hg
    exact hg.comp_contDiffWithinAt s heγ
  refine h2.congr_of_eventuallyEq_of_mem ?_ hs
  filter_upwards [(hbc s hs).eventually hgh, self_mem_nhdsWithin] with s' h3 hs'
  rw [← hhb s' hs', h3]

omit [CompactSpace X]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn 1) ∞ (Cn 1) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)]
  [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ, Cn 1) ∞ X]
  [IsManifold 𝓘(ℝ, Cn 1) ∞ X] [IsRiemannianManifold 𝓘(ℝ, Cn 1) X] in
/-- A path that is lifted through a conformal map is at least as long as `K` times the lift. -/
theorem mul_enorm_le_pathELength (hH : IsHermitianMetric 1 X) {T : Cn 1 → X} {δ K : ℝ}
    (hf : ∀ z ∈ ball (0 : Cn 1) δ, MDifferentiableAt 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) T z) (hK : 0 ≤ K)
    (hμ : ∀ z ∈ ball (0 : Cn 1) δ, K ≤ confFactor T z) {γ : ℝ → X} {b : ℝ → ℂ}
    (hbs : ContDiffOn ℝ 1 b (Icc 0 1)) (hbm : ∀ s ∈ Icc (0 : ℝ) 1, b s ∈ ball (0 : ℂ) δ)
    (hbT : ∀ s ∈ Icc (0 : ℝ) 1, T (b s • e₁) = γ s) :
    ENNReal.ofReal K * ‖b 1 - b 0‖ₑ ≤ Manifold.pathELength 𝓘(ℝ, Cn 1) γ 0 1 := by
  have hspeed (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ENNReal.ofReal K * ‖derivWithin b (Icc 0 1) s‖ₑ ≤
        ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, Cn 1) γ s 1‖ₑ := by
    have hIcc : Icc (0 : ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have hsI := Ioo_subset_Icc_self hs
    have hbd : DifferentiableAt ℝ b s :=
      (hbs.contDiffAt hIcc).differentiableAt one_ne_zero
    have hbδ := smul_e₁_mem_ball (hbm s hsI)
    have heq : γ =ᶠ[𝓝 s] fun s' ↦ T (b s' • e₁) := by
      filter_upwards [hIcc] with s' hs' using (hbT s' hs').symm
    rw [enorm_mfderiv_comp hH heq (hf _ hbδ) hbd, derivWithin_of_mem_nhds hIcc,
      ← ofReal_norm, ← ENNReal.ofReal_mul hK]
    gcongr
    exact hμ _ hbδ
  refine (mul_le_mul_right (eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hbs
    zero_le_one) _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    Manifold.pathELength_eq_lintegral_mfderiv_Ioo, ← restrict_Ioo_eq_restrict_Icc]
  exact setLIntegral_mono' measurableSet_Ioo hspeed

omit [CompactSpace X]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn 1) ∞ (Cn 1) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)]
  [BorelSpace X] in
/-- The lower bound of the distance: a short path stays in the image of the ball, where it can be
lifted. -/
theorem mul_dist_le_dist (hH : IsHermitianMetric 1 X) {S : SectionSystem X}
    (𝓜 : LocalModel S V 1 univ)
    (hT : ∀ x, ∀ z ∈ ball (0 : Cn 1) 𝓜.r₀,
      MDifferentiableAt 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) (𝓜.T₀ x) z) (x : X) {δ K t : ℝ}
    (hδr : δ ≤ 𝓜.r₀) (hK : 0 < K) (hμ : ∀ z ∈ ball (0 : Cn 1) δ, K ≤ confFactor (𝓜.T₀ x) z)
    {e : OpenPartialHomeomorph X (Cn 1)} (he : e ∈ atlas (Cn 1) X)
    (hfe : ∀ z ∈ ball (0 : Cn 1) δ, 𝓜.T₀ x z ∈ e.source) (ht0 : 0 < t)
    (htC : 8 * 𝓜.C ^ 2 * t = δ) {z z' : Cn 1} (hz : z ∈ ball (0 : Cn 1) t)
    (hz' : z' ∈ ball (0 : Cn 1) t) : K * dist z z' ≤ dist (𝓜.T₀ x z) (𝓜.T₀ x z') := by
  have hC1 := 𝓜.one_le_C
  have htδ : t ≤ δ := by
    have : 1 ≤ 8 * 𝓜.C ^ 2 := by nlinarith
    nlinarith
  set T := 𝓜.T₀ x with hTdef
  have hsubr : ball (0 : Cn 1) δ ⊆ ball 0 𝓜.r₀ := ball_subset_ball hδr
  have hf : ∀ w ∈ ball (0 : Cn 1) δ, MDifferentiableAt 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) T w :=
    fun w hw ↦ hT x w (hsubr hw)
  have hinj : InjOn T (ball 0 δ) := fun w hw w' hw' h ↦ by
    have h2 := 𝓜.le_dist x (mem_univ x) w (hsubr hw) w' (hsubr hw')
    rw [← hTdef, h, dist_self, mul_zero] at h2
    exact dist_le_zero.1 h2
  refine le_of_forall_pos_le_add fun τ hτ ↦ ?_
  set τ' := min τ (𝓜.C * t)
  have hτ'0 : 0 < τ' := lt_min hτ (by positivity)
  have hlt : Manifold.riemannianEDist 𝓘(ℝ, Cn 1) (T z) (T z') <
      ENNReal.ofReal (dist (T z) (T z') + τ') := by
    rw [← IsRiemannianManifold.out, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos dist_nonneg hτ'0)).2
      (lt_add_of_pos_right _ hτ'0)
  obtain ⟨γ, h0, h1, hγs, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hlt
  set β : ℝ → Cn 1 := fun s ↦ Function.invFunOn T (ball 0 δ) (γ s)
  have hlift (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ∃ w ∈ ball (0 : Cn 1) δ, T w = γ s :=
    exists_preimage_of_pathELength_lt 𝓜 x hδr ht0 htC hτ'0 (min_le_right _ _) hz hz' h0 hγs
      hlen hs
  have hβm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : β s ∈ ball (0 : Cn 1) δ :=
    Function.invFunOn_mem (hlift s hs)
  have hβT (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : T (β s) = γ s := Function.invFunOn_eq (hlift s hs)
  set b : ℝ → ℂ := fun s ↦ β s 0 with hb
  have hbm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : b s ∈ ball (0 : ℂ) δ :=
    apply_zero_mem_ball (hβm s hs)
  have hbT (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : T (b s • e₁) = γ s := by
    rw [hb]
    simp only [smul_e₁_self]
    exact hβT s hs
  have hbc : ContinuousOn b (Icc 0 1) := by
    have hβc : ContinuousOn β (Icc 0 1) := by
      intro s hs
      rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
      have hγc : Tendsto (fun s' ↦ 𝓜.C * dist (γ s') (γ s)) (𝓝[Icc 0 1] s) (𝓝 0) := by
        have := (tendsto_iff_dist_tendsto_zero.1 (hγs.continuousOn s hs)).const_mul 𝓜.C
        rwa [mul_zero] at this
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hγc
      filter_upwards [self_mem_nhdsWithin] with s' hs'
      have := 𝓜.le_dist x (mem_univ x) _ (hsubr (hβm s' hs')) _ (hsubr (hβm s hs))
      rwa [← hTdef, hβT s' hs', hβT s hs] at this
    exact (EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).continuous.comp_continuousOn hβc
  have hbs := contDiffOn_lift hH he hf hfe (fun w hw ↦ hK.trans_le (hμ w hw)) hγs hbc hbm hbT
  have hends (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (w : Cn 1) (hw : w ∈ ball (0 : Cn 1) δ)
      (hγw : γ s = T w) : b s = w 0 := by
    have : β s = w := hinj (hβm s hs) hw ((hβT s hs).trans hγw)
    rw [hb]
    exact congrArg (fun v : Cn 1 ↦ v 0) this
  have hb0 : b 0 = z 0 := hends 0 (left_mem_Icc.2 zero_le_one) z (ball_subset_ball htδ hz) h0
  have hb1 : b 1 = z' 0 := hends 1 (right_mem_Icc.2 zero_le_one) z' (ball_subset_ball htδ hz') h1
  have hlen' := (mul_enorm_le_pathELength hH hf hK.le hμ hbs hbm hbT).trans hlen.le
  have hn : ‖b 1 - b 0‖ = dist z z' := by
    rw [hb0, hb1, dist_comm, dist_eq_norm, ← norm_apply_zero (z' - z)]
    rfl
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hK.le, hn] at hlen'
  have h2 := (ENNReal.ofReal_le_ofReal_iff (add_nonneg dist_nonneg hτ'0.le)).1 hlen'
  linarith [min_le_left τ (𝓜.C * t)]

omit [CompactSpace X]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn 1) ∞ (Cn 1) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)]
  [BorelSpace X] in
/-- The distance between the images of two nearby points is given by the conformal factor at `0`,
up to the oscillation of the factor. -/
theorem dist_bounds (hH : IsHermitianMetric 1 X) {S : SectionSystem X}
    (𝓜 : LocalModel S V 1 univ)
    (hT : ∀ x, ∀ z ∈ ball (0 : Cn 1) 𝓜.r₀,
      MDifferentiableAt 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) (𝓜.T₀ x) z) (x : X) {δ η a : ℝ} (hδ : 0 < δ)
    (hδr : δ ≤ 𝓜.r₀) (hηa : η < a)
    (hμ : ∀ z ∈ ball (0 : Cn 1) δ, |confFactor (𝓜.T₀ x) z - a| ≤ η) (hη : 0 ≤ η)
    {e : OpenPartialHomeomorph X (Cn 1)} (he : e ∈ atlas (Cn 1) X)
    (hfe : ∀ z ∈ ball (0 : Cn 1) δ, 𝓜.T₀ x z ∈ e.source)
    {z z' : Cn 1} (hz : z ∈ ball (0 : Cn 1) (δ / (8 * 𝓜.C ^ 2)))
    (hz' : z' ∈ ball (0 : Cn 1) (δ / (8 * 𝓜.C ^ 2))) :
    |dist (𝓜.T₀ x z) (𝓜.T₀ x z') - a * dist z z'| ≤ η * dist z z' := by
  have hC1 := 𝓜.one_le_C
  set t := δ / (8 * 𝓜.C ^ 2) with ht
  have ht0 : 0 < t := by positivity
  have htC : 8 * 𝓜.C ^ 2 * t = δ := by rw [ht]; field_simp
  have htδ : t ≤ δ := by
    have : 1 ≤ 8 * 𝓜.C ^ 2 := by nlinarith
    nlinarith
  have hzδ : z ∈ ball (0 : Cn 1) δ := ball_subset_ball htδ hz
  have hzδ' : z' ∈ ball (0 : Cn 1) δ := ball_subset_ball htδ hz'
  have hf : ∀ w ∈ ball (0 : Cn 1) δ,
      MDifferentiableAt 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) (𝓜.T₀ x) w :=
    fun w hw ↦ hT x w (ball_subset_ball hδr hw)
  have hup := dist_le_mul_of_confFactor_le hH he hf hfe (K := a + η) (by linarith)
    (fun w hw ↦ by linarith [(abs_le.1 (hμ w hw)).2]) hzδ hzδ'
  have hlow := mul_dist_le_dist hH 𝓜 hT x (K := a - η) hδr (by linarith)
    (fun w hw ↦ by linarith [(abs_le.1 (hμ w hw)).1]) he hfe ht0 htC hz hz'
  rw [abs_le]
  constructor <;> linarith

end FM.Isotropic
