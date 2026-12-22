/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Volume
public import FeketeManifolds.Model.Defs

/-!
# The conformal factor of a holomorphic map of one variable into a hermitian manifold

A holomorphic map `f : ℂ¹ → X` into a manifold of dimension one with a hermitian metric is
conformal: the norm of `df(v)` is `confFactor f z * ‖v‖`. In a chart the factor is the product of
the factor of the chart and the absolute value of the derivative of the coordinate.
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

/-- The basis vector of `ℂ¹`. -/
abbrev e₁ : Cn 1 := EuclideanSpace.single 0 1

/-- A vector of `ℂ¹` is its coordinate times the basis vector. -/
theorem smul_e₁_self (z : Cn 1) : z 0 • e₁ = z := by
  ext i
  obtain rfl := Subsingleton.elim i 0
  simp

/-- The norm of a multiple of the basis vector. -/
theorem norm_smul_e₁ (t : ℂ) : ‖t • e₁‖ = ‖t‖ := by simp [norm_smul]

/-- The basis vector is a unit vector. -/
theorem norm_e₁ : ‖e₁‖ = 1 := by simp

/-- The norm of the coordinate is the norm of the vector. -/
theorem norm_apply_zero (z : Cn 1) : ‖z 0‖ = ‖z‖ := by
  conv_rhs => rw [← smul_e₁_self z, norm_smul_e₁]

/-- The basis embeds discs into balls. -/
theorem smul_e₁_mem_ball {t : ℂ} {r : ℝ} (ht : t ∈ ball (0 : ℂ) r) :
    t • e₁ ∈ ball (0 : Cn 1) r := by
  rwa [mem_ball_zero_iff, norm_smul_e₁, ← mem_ball_zero_iff]

/-- The coordinate sends balls to discs. -/
theorem apply_zero_mem_ball {z : Cn 1} {r : ℝ} (hz : z ∈ ball (0 : Cn 1) r) :
    z 0 ∈ ball (0 : ℂ) r := by
  rwa [mem_ball_zero_iff, norm_apply_zero, ← mem_ball_zero_iff]

omit [CompactSpace X] [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn 1) ∞ (Cn 1)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)] [IsRiemannianManifold 𝓘(ℝ, Cn 1) X]
  [IsManifold 𝓘(ℂ, Cn 1) ∞ X] [IsManifold 𝓘(ℝ, Cn 1) ∞ X] [MeasurableSpace X] [BorelSpace X] in
/-- For a hermitian metric, complex multiples in a tangent space scale the norm. -/
theorem norm_complex_smul (hH : IsHermitianMetric 1 X) (y : X) (c : ℂ) (u : Cn 1) :
    ‖(show TangentSpace 𝓘(ℝ, Cn 1) y from c • u)‖ =
      ‖c‖ * ‖(show TangentSpace 𝓘(ℝ, Cn 1) y from u)‖ := by
  set a : TangentSpace 𝓘(ℝ, Cn 1) y := u
  set b : TangentSpace 𝓘(ℝ, Cn 1) y := show Cn 1 from Complex.I • u
  have hII : inner ℝ b b = inner ℝ a a := hH y u u
  have hab : inner ℝ a b = 0 := by
    have h : inner ℝ b (show TangentSpace 𝓘(ℝ, Cn 1) y from Complex.I • Complex.I • u) =
        inner ℝ a b := hH y u (Complex.I • u)
    have h2 : (show TangentSpace 𝓘(ℝ, Cn 1) y from Complex.I • Complex.I • u) = -a := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
      rfl
    rw [h2, inner_neg_right, real_inner_comm] at h
    linarith
  have hc : (show TangentSpace 𝓘(ℝ, Cn 1) y from c • u) = c.re • a + c.im • b := by
    change c • u = c.re • u + c.im • Complex.I • u
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have hsq : ‖(show TangentSpace 𝓘(ℝ, Cn 1) y from c • u)‖ ^ 2 = (‖c‖ * ‖a‖) ^ 2 := by
    rw [hc, mul_pow, Complex.sq_norm, Complex.normSq_apply, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm a b, hab, hII]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hsq

omit [CompactSpace X] [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn 1) ∞ (Cn 1)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)] [IsRiemannianManifold 𝓘(ℝ, Cn 1) X]
  [IsManifold 𝓘(ℂ, Cn 1) ∞ X] [IsManifold 𝓘(ℝ, Cn 1) ∞ X] [MeasurableSpace X] [BorelSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)] in
/-- A holomorphic map is differentiable over `ℝ`, with the restriction of the derivative. -/
theorem hasMFDerivAt_real {f : Cn 1 → X} {z : Cn 1}
    (hf : MDifferentiableAt 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) f z) :
    HasMFDerivAt 𝓘(ℝ, Cn 1) 𝓘(ℝ, Cn 1) f z
      ((show Cn 1 →L[ℂ] Cn 1 from mfderiv 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) f z).restrictScalars ℝ) :=
  ⟨hf.hasMFDerivAt.1, hf.hasMFDerivAt.2.restrictScalars ℝ⟩

omit [CompactSpace X] [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn 1) ∞ (Cn 1)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)] [IsRiemannianManifold 𝓘(ℝ, Cn 1) X]
  [IsManifold 𝓘(ℂ, Cn 1) ∞ X] [IsManifold 𝓘(ℝ, Cn 1) ∞ X] [MeasurableSpace X] [BorelSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)] in
/-- A holomorphic map is differentiable over `ℝ`. -/
theorem mdifferentiableAt_real {f : Cn 1 → X} {z : Cn 1}
    (hf : MDifferentiableAt 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) f z) :
    MDifferentiableAt 𝓘(ℝ, Cn 1) 𝓘(ℝ, Cn 1) f z :=
  (hasMFDerivAt_real hf).mdifferentiableAt

omit [CompactSpace X] [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn 1) ∞ (Cn 1)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)] [IsRiemannianManifold 𝓘(ℝ, Cn 1) X]
  [IsManifold 𝓘(ℂ, Cn 1) ∞ X] [IsManifold 𝓘(ℝ, Cn 1) ∞ X] [MeasurableSpace X] [BorelSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)] in
/-- The real derivative of a holomorphic map is its complex derivative. -/
theorem mfderiv_real_eq {f : Cn 1 → X} {z : Cn 1}
    (hf : MDifferentiableAt 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) f z) (v : Cn 1) :
    (mfderiv 𝓘(ℝ, Cn 1) 𝓘(ℝ, Cn 1) f z v : Cn 1) =
      mfderiv 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) f z v := by
  rw [(hasMFDerivAt_real hf).mfderiv]
  rfl

/-- The norm of the metric at `y` of a vector read in the chart at `y`. -/
def nrm (y : X) (u : Cn 1) : ℝ := ‖(show TangentSpace 𝓘(ℝ, Cn 1) y from u)‖

/-- The conformal factor of the map `f` at `z`. -/
def confFactor (f : Cn 1 → X) (z : Cn 1) : ℝ :=
  nrm (f z) (mfderiv 𝓘(ℝ, Cn 1) 𝓘(ℝ, Cn 1) f z e₁)

/-- The conformal factor of the inverse of the chart `e`. -/
def chartFactor (e : OpenPartialHomeomorph X (Cn 1)) (ζ : ℂ) : ℝ :=
  nrm (e.symm (ζ • e₁)) (mfderiv 𝓘(ℝ, Cn 1) 𝓘(ℝ, Cn 1) e.symm (ζ • e₁) e₁)

/-- The map `f` in the coordinate of the chart `e`, as a function of one variable. -/
def coord (e : OpenPartialHomeomorph X (Cn 1)) (f : Cn 1 → X) (ζ : ℂ) : ℂ :=
  e (f (ζ • e₁)) 0

omit [CompactSpace X] [IsRiemannianManifold 𝓘(ℝ, Cn 1) X] [IsManifold 𝓘(ℂ, Cn 1) ∞ X]
  [MeasurableSpace X] [BorelSpace X] in
/-- The factor of a chart is continuous. -/
theorem continuousOn_chartFactor {e : OpenPartialHomeomorph X (Cn 1)}
    (he : e ∈ atlas (Cn 1) X) :
    ContinuousOn (chartFactor e) {ζ : ℂ | ζ • e₁ ∈ e.target} := by
  have hs : ContMDiffOn 𝓘(ℝ, Cn 1) 𝓘(ℝ, Cn 1) ∞ e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)
  have ht := hs.continuousOn_tangentMapWithin (by simp) e.open_target.uniqueMDiffOn
  have h1 : Continuous fun ζ : ℂ ↦
      (⟨ζ • e₁, e₁⟩ : TangentBundle 𝓘(ℝ, Cn 1) (Cn 1)) := by
    have := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Cn 1)).symm.continuous
    exact this.comp (show Continuous fun ζ : ℂ ↦
      ((ζ • e₁, e₁) : ModelProd (Cn 1) (Cn 1)) from
        (continuous_id.smul continuous_const).prodMk continuous_const)
  have h2 := ht.comp h1.continuousOn (s := {ζ : ℂ | ζ • e₁ ∈ e.target}) fun ζ hζ ↦ hζ
  have h3 := h2.inner_bundle (F := Cn 1) h2
  refine h3.sqrt.congr fun ζ hζ ↦ ?_
  simp only [chartFactor, nrm, mfderivWithin_of_isOpen e.open_target hζ]
  exact norm_eq_sqrt_real_inner _

omit [CompactSpace X] [IsRiemannianManifold 𝓘(ℝ, Cn 1) X] [IsManifold 𝓘(ℝ, Cn 1) ∞ X]
  [MeasurableSpace X] [BorelSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn 1) ∞ (Cn 1) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)] in
/-- A holomorphic map with values in a chart domain is holomorphic in the coordinate. -/
theorem differentiableOn_coord {e : OpenPartialHomeomorph X (Cn 1)}
    (he : e ∈ atlas (Cn 1) X) {f : Cn 1 → X} {r : ℝ}
    (hf : ∀ z ∈ ball (0 : Cn 1) r, MDifferentiableAt 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) f z)
    (hfe : ∀ z ∈ ball (0 : Cn 1) r, f z ∈ e.source) :
    DifferentiableOn ℂ (coord e f) (ball 0 r) := by
  intro t ht
  have hz := smul_e₁_mem_ball ht
  have h1 := ((mdifferentiable_of_mem_atlas (I := 𝓘(ℂ, Cn 1)) he).mdifferentiableAt
    (hfe _ hz)).comp (t • e₁) (hf _ hz)
  have h2 : DifferentiableAt ℂ (fun t : ℂ ↦ (e ∘ f) (t • e₁)) t :=
    DifferentiableAt.comp (f := fun t : ℂ ↦ t • e₁) t h1.differentiableAt
      (differentiableAt_id.smul_const e₁)
  exact ((differentiableAt_piLp 2).1 h2 0).differentiableWithinAt

omit [CompactSpace X] [IsRiemannianManifold 𝓘(ℝ, Cn 1) X] [IsManifold 𝓘(ℝ, Cn 1) ∞ X]
  [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ, Cn 1) ∞ X] [ChartedSpace (Cn 1) X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn 1) ∞ (Cn 1) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)] in
/-- The map is recovered from its coordinate. -/
theorem symm_coord {e : OpenPartialHomeomorph X (Cn 1)} {f : Cn 1 → X} {z : Cn 1}
    (hfe : f z ∈ e.source) : e.symm (coord e f (z 0) • e₁) = f z := by
  rw [coord, smul_e₁_self z, smul_e₁_self, e.left_inv hfe]

omit [CompactSpace X] [IsRiemannianManifold 𝓘(ℝ, Cn 1) X]
  [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℝ, Cn 1) ∞ X]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn 1) ∞ (Cn 1) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)] in
/-- The real derivative of a holomorphic map into a hermitian manifold is conformal, and the factor
is computed in any chart. -/
theorem nrm_mfderiv_eq (hH : IsHermitianMetric 1 X) {e : OpenPartialHomeomorph X (Cn 1)}
    (he : e ∈ atlas (Cn 1) X) {f : Cn 1 → X} {r : ℝ}
    (hf : ∀ z ∈ ball (0 : Cn 1) r, MDifferentiableAt 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) f z)
    (hfe : ∀ z ∈ ball (0 : Cn 1) r, f z ∈ e.source) {z : Cn 1} (hz : z ∈ ball (0 : Cn 1) r)
    (v : Cn 1) : nrm (f z) (mfderiv 𝓘(ℝ, Cn 1) 𝓘(ℝ, Cn 1) f z v) =
      chartFactor e (coord e f (z 0)) * ‖deriv (coord e f) (z 0)‖ * ‖v‖ := by
  set h := coord e f
  set H : Cn 1 → Cn 1 := fun z ↦ h (z 0) • e₁
  have hd : DifferentiableAt ℂ h (z 0) := (differentiableOn_coord he hf hfe).differentiableAt
    (isOpen_ball.mem_nhds (apply_zero_mem_ball hz))
  have hproj : HasFDerivAt (fun y : Cn 1 ↦ y 0)
      (EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ) z :=
    (EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).hasFDerivAt
  have h1 : HasFDerivAt (fun y : Cn 1 ↦ h (y 0))
      (deriv h (z 0) • (EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ)) z :=
    HasDerivAt.comp_hasFDerivAt (f := fun y : Cn 1 ↦ y 0) z hd.hasDerivAt hproj
  have hH' : HasFDerivAt H ((deriv h (z 0) • (EuclideanSpace.proj (0 : Fin 1) :
      Cn 1 →L[ℂ] ℂ)).smulRight e₁) z := h1.smul_const e₁
  have htarget : H z ∈ e.target := by
    change coord e f (z 0) • e₁ ∈ e.target
    rw [coord, smul_e₁_self z, smul_e₁_self]
    exact e.map_source (hfe z hz)
  have hs : MDifferentiableAt 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) e.symm (H z) :=
    (mdifferentiable_of_mem_atlas (I := 𝓘(ℂ, Cn 1)) he).mdifferentiableAt_symm htarget
  have heq : f =ᶠ[𝓝 z] e.symm ∘ H := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact (symm_coord (hfe y hy)).symm
  have hcomp := hs.hasMFDerivAt.comp z (hasMFDerivAt_iff_hasFDerivAt.2 hH')
  have hderiv : (mfderiv 𝓘(ℝ, Cn 1) 𝓘(ℝ, Cn 1) f z v : Cn 1) =
      (v 0 * deriv h (z 0)) •
        (show Cn 1 from mfderiv 𝓘(ℝ, Cn 1) 𝓘(ℝ, Cn 1) e.symm (H z) e₁) := by
    rw [mfderiv_real_eq (hf z hz), mfderiv_real_eq hs, heq.mfderiv_eq, hcomp.mfderiv]
    set D : Cn 1 →L[ℂ] Cn 1 := mfderiv 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) e.symm (H z)
    change (show Cn 1 from D ((deriv h (z 0) * v 0) • e₁)) =
      (v 0 * deriv h (z 0)) • (show Cn 1 from D e₁)
    change D ((deriv h (z 0) * v 0) • e₁) = (v 0 * deriv h (z 0)) • D e₁
    rw [map_smul, mul_comm]
  have hpt : f z = e.symm (h (z 0) • e₁) := (symm_coord (hfe z hz)).symm
  rw [hderiv, nrm, norm_complex_smul hH, chartFactor, ← hpt, norm_mul, norm_apply_zero, hpt]
  change ‖v‖ * ‖deriv h (z 0)‖ *
      nrm (e.symm (H z)) (mfderiv 𝓘(ℝ, Cn 1) 𝓘(ℝ, Cn 1) e.symm (H z) e₁) =
    nrm (e.symm (H z)) (mfderiv 𝓘(ℝ, Cn 1) 𝓘(ℝ, Cn 1) e.symm (H z) e₁) *
      ‖deriv h (z 0)‖ * ‖v‖
  ring

omit [CompactSpace X] [IsRiemannianManifold 𝓘(ℝ, Cn 1) X]
  [MeasurableSpace X] [BorelSpace X] in
/-- The conformal factor is continuous. -/
theorem continuousOn_confFactor (hH : IsHermitianMetric 1 X)
    {e : OpenPartialHomeomorph X (Cn 1)} (he : e ∈ atlas (Cn 1) X) {f : Cn 1 → X} {r : ℝ}
    (hf : ∀ z ∈ ball (0 : Cn 1) r, MDifferentiableAt 𝓘(ℂ, Cn 1) 𝓘(ℂ, Cn 1) f z)
    (hfe : ∀ z ∈ ball (0 : Cn 1) r, f z ∈ e.source) :
    ContinuousOn (confFactor f) (ball 0 r) := by
  set h := coord e f
  have hd : DifferentiableOn ℂ h (ball 0 r) := differentiableOn_coord he hf hfe
  have hproj : Continuous fun z : Cn 1 ↦ z 0 :=
    (EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).continuous
  have hmaps : MapsTo (fun z : Cn 1 ↦ z 0) (ball (0 : Cn 1) r) (ball (0 : ℂ) r) :=
    fun z hz ↦ apply_zero_mem_ball hz
  have hμ : ContinuousOn (fun z ↦ chartFactor e (h (z 0)) * ‖deriv h (z 0)‖)
      (ball (0 : Cn 1) r) := by
    refine ContinuousOn.mul ?_ ?_
    · refine (continuousOn_chartFactor he).comp
        (hd.continuousOn.comp hproj.continuousOn hmaps) fun z hz ↦ ?_
      change coord e f (z 0) • e₁ ∈ e.target
      rw [coord, smul_e₁_self z, smul_e₁_self]
      exact e.map_source (hfe z hz)
    · exact ((hd.deriv isOpen_ball).continuousOn.comp hproj.continuousOn hmaps).norm
  refine hμ.congr fun z hz ↦ ?_
  rw [confFactor, nrm_mfderiv_eq hH he hf hfe hz, norm_e₁, mul_one]

end FM.Isotropic
