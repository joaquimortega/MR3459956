/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Isotropic.Factor

import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# The density of the volume is the square of the conformal factor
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
  [IsManifold 𝓘(ℝ, Cn 1) ∞ X]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn 1) ∞ (Cn 1) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)] in
/-- The density of the metric volume in a chart is the square of the factor of the chart. -/
theorem sqrt_det_gram (hH : IsHermitianMetric 1 X) (a : X) {ζ : ℂ}
    (hζ : ζ • e₁ ∈ (chartAt (Cn 1) a).target) :
    √(gram 1 a (ζ • e₁)).det = chartFactor (chartAt (Cn 1) a) ζ ^ 2 := by
  have hs : MDifferentiableAt 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) (chartAt (Cn 1) a).symm (ζ • e₁) :=
    (mdifferentiable_of_mem_atlas (I := 𝓘(ℂ, Cn 1))
      (chart_mem_atlas (Cn 1) a)).mdifferentiableAt_symm hζ
  set y := (chartAt (Cn 1) a).symm (ζ • e₁)
  set D : Cn 1 →L[ℂ] Cn 1 :=
    mfderiv 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) (chartAt (Cn 1) a).symm (ζ • e₁)
  set u : TangentSpace 𝓘(ℝ, Cn 1) y := show Cn 1 from D e₁
  set v : TangentSpace 𝓘(ℝ, Cn 1) y := show Cn 1 from Complex.I • D e₁
  have hreal (w : Cn 1) : (show Cn 1 from
      mfderiv 𝓘(ℝ, Cn 1) 𝓘(ℝ, Cn 1) (chartAt (Cn 1) a).symm (ζ • e₁) w) = D w :=
    mfderiv_real_eq hs w
  have hfac : chartFactor (chartAt (Cn 1) a) ζ = ‖u‖ := by
    change ‖(show TangentSpace 𝓘(ℝ, Cn 1) y from
      (show Cn 1 from mfderiv 𝓘(ℝ, Cn 1) 𝓘(ℝ, Cn 1) (chartAt (Cn 1) a).symm (ζ • e₁) e₁))‖ = ‖u‖
    rw [hreal]
  have hvu : ‖v‖ = ‖u‖ := by
    have h := norm_complex_smul hH y Complex.I (D e₁)
    rw [Complex.norm_I, one_mul] at h
    exact h
  have huv : inner ℝ u v = 0 := by
    have h : inner ℝ v (show TangentSpace 𝓘(ℝ, Cn 1) y from
        Complex.I • Complex.I • D e₁) = inner ℝ u v := hH y (D e₁) (Complex.I • D e₁)
    have h2 : (show TangentSpace 𝓘(ℝ, Cn 1) y from Complex.I • Complex.I • D e₁) = -u := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
      rfl
    rw [h2, inner_neg_right, real_inner_comm] at h
    linarith
  have hgram : gram 1 a (ζ • e₁) = Matrix.diagonal fun _ ↦ ‖u‖ ^ 2 := by
    have h1 (j : Fin 1 ⊕ Fin 1) : (show TangentSpace 𝓘(ℝ, Cn 1) y from
        (show Cn 1 from mfderiv 𝓘(ℝ, Cn 1) 𝓘(ℝ, Cn 1) (chartAt (Cn 1) a).symm (ζ • e₁)
          (realVec 1 j))) = Sum.elim (fun _ ↦ u) (fun _ ↦ v) j := by
      rw [hreal]
      rcases j with j | j <;> obtain rfl := Subsingleton.elim j 0
      · rfl
      · change D (Complex.I • e₁) = Complex.I • D e₁
        exact map_smul D _ _
    ext j k
    change inner ℝ (show TangentSpace 𝓘(ℝ, Cn 1) y from
      (show Cn 1 from mfderiv 𝓘(ℝ, Cn 1) 𝓘(ℝ, Cn 1) (chartAt (Cn 1) a).symm (ζ • e₁)
        (realVec 1 j))) (show TangentSpace 𝓘(ℝ, Cn 1) y from
      (show Cn 1 from mfderiv 𝓘(ℝ, Cn 1) 𝓘(ℝ, Cn 1) (chartAt (Cn 1) a).symm (ζ • e₁)
        (realVec 1 k))) = _
    rw [h1, h1]
    rcases j with j | j <;> rcases k with k | k <;> obtain rfl := Subsingleton.elim j 0 <;>
      obtain rfl := Subsingleton.elim k 0 <;>
      simp [huv, real_inner_comm u v, hvu]
  rw [hgram, hfac, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin]
  exact Real.sqrt_sq (sq_nonneg _)

/-- The determinant over `ℝ` of a multiplication by a complex number on `ℂ¹`. -/
theorem det_smul_restrictScalars (c : ℂ) :
    (((c • ContinuousLinearMap.id ℂ (Cn 1)).restrictScalars ℝ).det) = ‖c‖ ^ 2 := by
  change LinearMap.det ((c • (LinearMap.id : Cn 1 →ₗ[ℂ] Cn 1)).restrictScalars ℝ) = _
  rw [LinearMap.det_restrictScalars_eq_normSq, LinearMap.det_smul, finrank_euclideanSpace_fin,
    pow_one, LinearMap.det_id, mul_one, Complex.sq_norm]

omit [IsRiemannianManifold 𝓘(ℝ, Cn 1) X] in
/-- The volume of the image of a set by `T₀ x` is the integral of the squared conformal factor. -/
theorem lintegral_J_eq (hV : IsVolume 1 V) (hH : IsHermitianMetric 1 X)
    {S : SectionSystem X} (𝓜 : LocalModel S V 1 univ) (x : X) {s : ℝ} (hsr : s ≤ 𝓜.r₀)
    (hf : ∀ z ∈ ball (0 : Cn 1) s, MDifferentiableAt 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) (𝓜.T₀ x) z)
    (hfe : ∀ z ∈ ball (0 : Cn 1) s, 𝓜.T₀ x z ∈ (chartAt (Cn 1) x).source)
    {A : Set (Cn 1)} (hA : A ⊆ ball (0 : Cn 1) s) (hAm : MeasurableSet A) :
    ∫⁻ z in A, ENNReal.ofReal (𝓜.J₀ x z) =
        ∫⁻ z in A, ENNReal.ofReal (confFactor (𝓜.T₀ x) z ^ 2) ∧
      ∫⁻ z in A, ENNReal.ofReal (𝓜.J₀ x z) ≠ ⊤ := by
  set e := chartAt (Cn 1) x with he
  have heat : e ∈ atlas (Cn 1) X := chart_mem_atlas (Cn 1) x
  set h := coord e (𝓜.T₀ x) with hh
  have hd : DifferentiableOn ℂ h (ball 0 s) := differentiableOn_coord heat hf hfe
  set H : Cn 1 → Cn 1 := fun z ↦ h (z 0) • e₁ with hHdef
  have hHT : ∀ z ∈ ball (0 : Cn 1) s, H z = e (𝓜.T₀ x z) := fun z _ ↦ by
    rw [hHdef, hh]
    change e (𝓜.T₀ x (z 0 • e₁)) 0 • e₁ = e (𝓜.T₀ x z)
    rw [smul_e₁_self z, smul_e₁_self]
  have htarget : ∀ z ∈ ball (0 : Cn 1) s, H z ∈ e.target := fun z hz ↦ by
    rw [hHT z hz]; exact e.map_source (hfe z hz)
  have hconf : ∀ z ∈ ball (0 : Cn 1) s,
      confFactor (𝓜.T₀ x) z = chartFactor e (h (z 0)) * ‖deriv h (z 0)‖ := fun z hz ↦ by
    rw [confFactor, nrm_mfderiv_eq hH heat hf hfe hz, norm_e₁, mul_one]
  have hAr : A ⊆ ball (0 : Cn 1) 𝓜.r₀ := hA.trans (ball_subset_ball hsr)
  obtain ⟨hm, hvol⟩ := 𝓜.volume_image x (mem_univ x) A hAr hAm
  have := hV.isFiniteMeasure
  refine ⟨?_, by rw [← hvol]; exact measure_ne_top _ _⟩
  have hsrc : 𝓜.T₀ x '' A ⊆ e.source := image_subset_iff.2 fun z hz ↦ hfe z (hA hz)
  have himage : e '' (𝓜.T₀ x '' A) = H '' A := by
    rw [image_image]
    exact image_congr fun z hz ↦ (hHT z (hA hz)).symm
  rw [← hvol, hV x _ hm hsrc, ← he, himage]
  have hderiv : ∀ z ∈ A, HasFDerivWithinAt H
      ((deriv h (z 0) • ContinuousLinearMap.id ℂ (Cn 1)).restrictScalars ℝ) A z := by
    intro z hz
    have hdz : DifferentiableAt ℂ h (z 0) :=
      hd.differentiableAt (isOpen_ball.mem_nhds (apply_zero_mem_ball (hA hz)))
    have hp : HasFDerivAt (fun y : Cn 1 ↦ y 0)
        (EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ) z :=
      (EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).hasFDerivAt
    have h1 : HasFDerivAt (fun y : Cn 1 ↦ h (y 0))
        (deriv h (z 0) • (EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ)) z :=
      HasDerivAt.comp_hasFDerivAt (f := fun y : Cn 1 ↦ y 0) z hdz.hasDerivAt hp
    have h2 : HasFDerivAt H (deriv h (z 0) • ContinuousLinearMap.id ℂ (Cn 1)) z := by
      refine (h1.smul_const e₁).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      change (deriv h (z 0) * v 0) • e₁ = deriv h (z 0) • v
      rw [mul_smul, smul_e₁_self]
    exact (h2.restrictScalars ℝ).hasFDerivWithinAt
  have hinj : InjOn H A := by
    intro z hz z' hz' heq
    have h1 : 𝓜.T₀ x z = 𝓜.T₀ x z' := by
      refine e.injOn (hfe z (hA hz)) (hfe z' (hA hz')) ?_
      rw [← hHT z (hA hz), ← hHT z' (hA hz'), heq]
    have h2 := 𝓜.le_dist x (mem_univ x) z (hAr hz) z' (hAr hz')
    rw [h1, dist_self, mul_zero] at h2
    exact dist_le_zero.1 h2
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hAm hderiv hinj]
  refine setLIntegral_congr_fun hAm fun z hz ↦ ?_
  dsimp only
  have hz' := htarget z (hA hz)
  rw [det_smul_restrictScalars, abs_of_nonneg (sq_nonneg _), sqrt_det_gram hH x hz',
    ← ENNReal.ofReal_mul (sq_nonneg _), hconf z (hA hz)]
  congr 1
  ring

/-- Two nonnegative continuous functions with the same integrals on the subsets of a ball have the
same value at the centre. -/
theorem eq_at_zero_of_lintegral_eq {f g : Cn 1 → ℝ} {s : ℝ} (hs : 0 < s)
    (hfc : ContinuousOn f (ball 0 s)) (hgc : ContinuousOn g (ball 0 s))
    (hf0 : ∀ z ∈ ball (0 : Cn 1) s, 0 ≤ f z) (hg0 : ∀ z ∈ ball (0 : Cn 1) s, 0 ≤ g z)
    (hint : ∀ A ⊆ ball (0 : Cn 1) s, MeasurableSet A →
      ∫⁻ z in A, ENNReal.ofReal (f z) = ∫⁻ z in A, ENNReal.ofReal (g z) ∧
      ∫⁻ z in A, ENNReal.ofReal (f z) ≠ ⊤) : f 0 = g 0 := by
  have h0s : (0 : Cn 1) ∈ ball (0 : Cn 1) s := mem_ball_self hs
  -- a strict inequality at `0` would give a strict inequality of the integrals on a ball
  have aux (f g : Cn 1 → ℝ) (hfc : ContinuousOn f (ball 0 s)) (hgc : ContinuousOn g (ball 0 s))
      (hf0 : ∀ z ∈ ball (0 : Cn 1) s, 0 ≤ f z) (hlt : f 0 < g 0)
      (hfin : ∀ A ⊆ ball (0 : Cn 1) s, MeasurableSet A →
        ∫⁻ z in A, ENNReal.ofReal (f z) = ∫⁻ z in A, ENNReal.ofReal (g z) ∧
        ∫⁻ z in A, ENNReal.ofReal (f z) ≠ ⊤) : False := by
    obtain ⟨t, ht, htsub⟩ := Metric.mem_nhds_iff.1 (inter_mem (isOpen_ball.mem_nhds h0s)
      ((hfc.continuousAt (isOpen_ball.mem_nhds h0s)).eventually_lt
        (hgc.continuousAt (isOpen_ball.mem_nhds h0s)) hlt))
    have hts : ball (0 : Cn 1) t ⊆ ball 0 s := fun z hz ↦ (htsub hz).1
    obtain ⟨heq, hne⟩ := hfin _ hts measurableSet_ball
    refine heq.not_lt (lintegral_strict_mono ?_ ?_ hne ?_)
    · rw [Ne, Measure.restrict_eq_zero]
      exact (measure_ball_pos volume _ ht).ne'
    · exact ((hgc.mono hts).aemeasurable measurableSet_ball).ennreal_ofReal
    · refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz ↦ ?_)
      have h1 := (htsub hz).2
      exact (ENNReal.ofReal_lt_ofReal_iff ((hf0 z (htsub hz).1).trans_lt h1)).2 h1
  rcases lt_trichotomy (f 0) (g 0) with h | h | h
  · exact (aux f g hfc hgc hf0 h hint).elim
  · exact h
  · refine (aux g f hgc hfc hg0 h fun A hA hAm ↦ ?_).elim
    obtain ⟨h1, h2⟩ := hint A hA hAm
    exact ⟨h1.symm, h1 ▸ h2⟩

omit [IsRiemannianManifold 𝓘(ℝ, Cn 1) X] in
/-- The density `J₀ x` of the local model at `0` is the square of the conformal factor. -/
theorem J_eq_confFactor_sq (hV : IsVolume 1 V) (hH : IsHermitianMetric 1 X)
    {S : SectionSystem X} (𝓜 : LocalModel S V 1 univ)
    (hT : ∀ x, ∀ z ∈ ball (0 : Cn 1) 𝓜.r₀,
      MDifferentiableAt 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) (𝓜.T₀ x) z) (x : X) :
    𝓜.J₀ x 0 = confFactor (𝓜.T₀ x) 0 ^ 2 := by
  have h0 : (0 : Cn 1) ∈ ball (0 : Cn 1) 𝓜.r₀ := mem_ball_self 𝓜.r₀_pos
  set e := chartAt (Cn 1) x
  have heat : e ∈ atlas (Cn 1) X := chart_mem_atlas (Cn 1) x
  obtain ⟨s, hs, hsub⟩ : ∃ s > 0, ball (0 : Cn 1) s ⊆
      ball 0 𝓜.r₀ ∩ 𝓜.T₀ x ⁻¹' e.source := by
    refine Metric.mem_nhds_iff.1 (inter_mem (isOpen_ball.mem_nhds h0) ?_)
    refine (hT x 0 h0).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds ?_)
    rw [𝓜.T_zero x (mem_univ x)]
    exact mem_chart_source (Cn 1) x
  have hf : ∀ z ∈ ball (0 : Cn 1) s, MDifferentiableAt 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) (𝓜.T₀ x) z :=
    fun z hz ↦ hT x z (hsub hz).1
  have hfe : ∀ z ∈ ball (0 : Cn 1) s, 𝓜.T₀ x z ∈ e.source := fun z hz ↦ (hsub hz).2
  have hμc : ContinuousOn (fun z ↦ confFactor (𝓜.T₀ x) z ^ 2) (ball 0 s) :=
    (continuousOn_confFactor hH heat hf hfe).pow 2
  have hJc : ContinuousOn (𝓜.J₀ x) (ball 0 s) :=
    (𝓜.continuousOn_J x (mem_univ x)).mono fun z hz ↦ (hsub hz).1
  have hsr : s ≤ 𝓜.r₀ := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : (𝓜.r₀ : ℂ) • e₁ ∈ ball (0 : Cn 1) s := by
      rwa [mem_ball_zero_iff, norm_smul_e₁, Complex.norm_of_nonneg 𝓜.r₀_pos.le]
    have h2 := (hsub h1).1
    rw [mem_ball_zero_iff, norm_smul_e₁, Complex.norm_of_nonneg 𝓜.r₀_pos.le] at h2
    exact lt_irrefl _ h2
  refine eq_at_zero_of_lintegral_eq hs hJc hμc (fun z hz ↦ ?_) (fun z _ ↦ sq_nonneg _)
    fun A hA hAm ↦ lintegral_J_eq hV hH 𝓜 x hsr hf hfe hA hAm
  exact (inv_nonneg.2 (zero_le_one.trans 𝓜.one_le_C)).trans
    (𝓜.J_mem x (mem_univ x) z (hsub hz).1).1

end FM.Isotropic
