/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Gluing
public import FeketeManifolds.Geometry.Big.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Sections supported in a chart

The smooth section given in one frame by a compactly supported function of the coordinates of a
chart: its pointwise norm, its integrals and its `∂̄`-energy.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle TauCeti
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Cn n) X]

/-- The section given in the frame `i₀` by the function `u` of the coordinates of the chart `e`,
extended by zero. -/
def extSection (E : HermitianLineBundle n X) (i₀ : E.ι) (e : OpenPartialHomeomorph X (Cn n))
    (u : Cn n → ℂ) (i : E.ι) (x : X) : ℂ :=
  haveI := Classical.dec
  if x ∈ E.U i ∧ x ∈ E.U i₀ ∧ x ∈ e.source then E.g i i₀ x * u (e x) else 0

/-- The support condition: `u` lives on a compact set that stays in the frame. -/
structure Fitting (E : HermitianLineBundle n X) (i₀ : E.ι) (e : OpenPartialHomeomorph X (Cn n))
    (K : Set (Cn n)) : Prop where
  isCompact : IsCompact K
  subset : K ⊆ e.target
  mem_U : ∀ z ∈ K, e.symm z ∈ E.U i₀

variable {E : HermitianLineBundle n X} {i₀ : E.ι} {e : OpenPartialHomeomorph X (Cn n)}
  {K : Set (Cn n)} {u : Cn n → ℂ}

/-- Away from the compact set, a function supported in it vanishes in the coordinates. -/
theorem Fitting.eventually_zero (h : Fitting E i₀ e K) {M : Type*} [Zero M] {f : Cn n → M}
    (hf : tsupport f ⊆ K) {x : X} (hx : x ∉ e.symm '' K) :
    ∀ᶠ y in 𝓝 x, y ∈ e.source → f (e y) = 0 := by
  have hc : IsCompact (e.symm '' K) :=
    h.isCompact.image_of_continuousOn (e.continuousOn_symm.mono h.subset)
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hx] with y hy hys
  refine image_eq_zero_of_notMem_tsupport fun hm ↦ hy ?_
  exact ⟨e y, hf hm, e.left_inv hys⟩

private theorem mem_of_mem_image (h : Fitting E i₀ e K) {x : X} (hx : x ∈ e.symm '' K) :
    x ∈ e.source ∧ x ∈ E.U i₀ := by
  obtain ⟨z, hz, rfl⟩ := hx
  exact ⟨e.map_target (h.subset hz), h.mem_U z hz⟩

/-- A function of the chart with compact support, times a continuous weight, is continuous on
`X`. -/
theorem continuous_extWeight (h : Fitting E i₀ e K) {f : Cn n → ℝ} (hf : Continuous f)
    (hfK : tsupport f ⊆ K) [DecidablePred (· ∈ e.source)] :
    Continuous fun x ↦ if x ∈ e.source then f (e x) * Real.exp (-E.φ i₀ x) else 0 := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  by_cases hx : x ∈ e.symm '' K
  · obtain ⟨hxs, hxU⟩ := mem_of_mem_image h hx
    have ho : IsOpen (e.source ∩ E.U i₀) := e.open_source.inter (E.isOpen_U i₀)
    have hc : ContinuousAt (fun x ↦ f (e x) * Real.exp (-E.φ i₀ x)) x :=
      (hf.continuousAt.comp (e.continuousAt hxs)).mul
        (((E.contMDiffOn_φ i₀).continuousOn.continuousAt
          ((E.isOpen_U i₀).mem_nhds hxU)).neg.rexp)
    refine hc.congr ?_
    filter_upwards [ho.mem_nhds ⟨hxs, hxU⟩] with y hy
    rw [ite_eq_left hy.1]
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [h.eventually_zero hfK hx] with y hy
    split_ifs with hys
    · rw [hy hys, zero_mul]
    · rfl

/-- The pointwise norm of the extended section. -/
theorem norm_sq_val_extSection (h : Fitting E i₀ e K) (huK : tsupport u ⊆ K) (x : X)
    [Decidable (x ∈ e.source)] :
    ‖E.val (extSection E i₀ e u) x‖ ^ 2 =
      if x ∈ e.source then ‖u (e x)‖ ^ 2 * Real.exp (-E.φ i₀ x) else 0 := by
  have hidx : x ∈ E.U (E.idx x) := (E.exists_mem_U x).choose_spec
  rw [HermitianLineBundle.val, extSection]
  by_cases hx : x ∈ E.U i₀ ∧ x ∈ e.source
  · rw [ite_eq_left ⟨hidx, hx⟩, ite_eq_left hx.2]
    have hg : ‖E.g (E.idx x) i₀ x‖ ^ 2 = Real.exp (E.φ (E.idx x) x - E.φ i₀ x) := by
      rw [E.φ_sub _ _ x ⟨hidx, hx.1⟩, Real.exp_log]
      exact pow_pos (norm_pos_iff.2 (E.g_ne_zero ⟨hidx, hx.1⟩)) 2
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, mul_pow, mul_pow,
      hg, ← Real.exp_natCast_mul]
    have : Real.exp (-E.φ i₀ x) = Real.exp (E.φ (E.idx x) x - E.φ i₀ x) *
        Real.exp ((2 : ℕ) * (-E.φ (E.idx x) x / 2)) := by
      rw [← Real.exp_add]
      push_cast
      ring_nf
    rw [this]
    ring
  · rw [ite_eq_right fun h' ↦ hx h'.2, zero_mul, norm_zero, zero_pow two_ne_zero]
    split_ifs with hxs
    swap
    · rfl
    have hxK : x ∉ e.symm '' K := fun h' ↦ hx ⟨(mem_of_mem_image h h').2, hxs⟩
    rw [(h.eventually_zero huK hxK).self_of_nhds hxs, norm_zero, zero_pow two_ne_zero, zero_mul]

/-- The extended section is a smooth section. -/
theorem isSmoothSection_extSection [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
    (h : Fitting E i₀ e K) (he : e ∈ atlas (Cn n) X) (hu : ContDiff ℝ ∞ u)
    (huK : tsupport u ⊆ K) : E.IsSmoothSection (extSection E i₀ e u) := by
  classical
  refine ⟨fun i x hx ↦ ?_, fun i j x hx ↦ ?_⟩
  · refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases hxK : x ∈ e.symm '' K
    · obtain ⟨hxs, hxU⟩ := mem_of_mem_image h hxK
      have ho : IsOpen (E.U i ∩ E.U i₀ ∩ e.source) :=
        ((E.isOpen_U i).inter (E.isOpen_U i₀)).inter e.open_source
      have hxo : x ∈ E.U i ∩ E.U i₀ ∩ e.source := ⟨⟨hx, hxU⟩, hxs⟩
      have hs : ContDiffOn ℝ ∞ (E.g i i₀ ∘ e.symm)
          (e.target ∩ e.symm ⁻¹' (E.U i ∩ E.U i₀)) :=
        contDiffOn_real_of_differentiableOn
          (e.isOpen_inter_preimage_symm ((E.isOpen_U i).inter (E.isOpen_U i₀)))
          (differentiableOn_comp_symm (E.mdifferentiableOn_g i i₀) he)
      have hec : ContMDiffAt 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) ∞ e x :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hxs
      have hat : ContDiffAt ℝ ∞ (E.g i i₀ ∘ e.symm) (e x) := by
        refine hs.contDiffAt ((e.isOpen_inter_preimage_symm
          ((E.isOpen_U i).inter (E.isOpen_U i₀))).mem_nhds ⟨e.map_source hxs, ?_⟩)
        rw [mem_preimage, e.left_inv hxs]
        exact ⟨hx, hxU⟩
      refine ((hat.mul hu.contDiffAt).contMDiffAt.comp x hec).congr_of_eventuallyEq ?_
      filter_upwards [ho.mem_nhds hxo] with y hy
      simp only [extSection, Function.comp_apply]
      rw [ite_eq_left ⟨hy.1.1, hy.1.2, hy.2⟩, e.left_inv hy.2]
    · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [h.eventually_zero huK hxK] with y hy
      simp only [extSection]
      split_ifs with h'
      · rw [hy h'.2.2, mul_zero]
      · rfl
  · by_cases h' : x ∈ E.U i₀ ∧ x ∈ e.source
    · simp only [extSection]
      rw [ite_eq_left ⟨hx.1, h'⟩, ite_eq_left ⟨hx.2, h'⟩, ← mul_assoc,
        E.g_mul i j i₀ x ⟨hx, h'.1⟩]
    · simp only [extSection]
      rw [ite_eq_right fun h ↦ h' h.2, ite_eq_right fun h ↦ h' h.2, mul_zero]

variable [MeasurableSpace X] {V : Measure X}

/-- The integral over the image of a ball in a chart of a good atlas. -/
theorem setIntegral_image_symm [BorelSpace X] (𝒜 : GoodAtlas n X V) (j : Fin 𝒜.N) {a : Cn n}
    {t : ℝ} (hat : ball a t ⊆ closedBall (𝒜.c j) (4 * 𝒜.ρ)) {g : X → ℝ} (hg : Continuous g) :
    ∫ x in (𝒜.e j).symm '' ball a t, g x ∂V =
      ∫ z in ball a t, 𝒜.w j z * g ((𝒜.e j).symm z) := by
  set e := 𝒜.e j with he
  have htar : ball a t ⊆ e.target := hat.trans (𝒜.closedBall_subset j)
  set S := e.symm '' ball a t
  have hSeq : S = e.source ∩ e ⁻¹' ball a t := e.symm_image_eq_source_inter_preimage htar
  have hSo : IsOpen S := hSeq ▸ e.isOpen_inter_preimage isOpen_ball
  have hSs : S ⊆ e.source := hSeq ▸ inter_subset_left
  have heS : AEMeasurable e (V.restrict S) :=
    (e.continuousOn.mono hSs).aemeasurable hSo.measurableSet
  have hw : ContinuousOn (𝒜.w j) (ball a t) := (𝒜.contDiffOn_w j).continuousOn.mono htar
  have hwm : AEMeasurable (fun z ↦ ENNReal.ofReal (𝒜.w j z)) (volume.restrict (ball a t)) :=
    (hw.aemeasurable measurableSet_ball).ennreal_ofReal
  have hmap : (V.restrict S).map e =
      (volume.restrict (ball a t)).withDensity fun z ↦ ENNReal.ofReal (𝒜.w j z) := by
    refine Measure.ext fun T hT ↦ ?_
    have hmeas : MeasurableSet (e ⁻¹' T ∩ S) := by
      have h1 : Measurable (e.source.domRestrict e) := e.continuousOn.domRestrict.measurable
      have h2 := e.open_source.measurableSet.subtype_image (h1 hT)
      have h3 : e ⁻¹' T ∩ S = (Subtype.val '' (e.source.domRestrict e ⁻¹' T)) ∩ S := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists, domRestrict_apply,
          exists_and_right, exists_eq_right]
        exact ⟨fun h ↦ ⟨⟨hSs h.2, h.1⟩, h.2⟩, fun h ↦ ⟨h.1.2, h.2⟩⟩
      rw [h3]
      exact h2.inter hSo.measurableSet
    have himg : e '' (e ⁻¹' T ∩ S) = T ∩ ball a t := by
      ext z
      constructor
      · rintro ⟨x, ⟨hxT, y, hy, rfl⟩, rfl⟩
        refine ⟨hxT, ?_⟩
        rwa [e.right_inv (htar hy)]
      · rintro ⟨hzT, hz⟩
        have h := e.right_inv (htar hz)
        exact ⟨e.symm z, ⟨by rwa [mem_preimage, h], mem_image_of_mem _ hz⟩, h⟩
    rw [Measure.map_apply_of_aemeasurable heS hT,
      Measure.restrict_apply₀' hSo.measurableSet.nullMeasurableSet,
      𝒜.volume_eq j _ (inter_subset_right.trans hSs) hmeas, ← he, himg, withDensity_apply _ hT,
      Measure.restrict_restrict hT]
  have hgc : ContinuousOn (fun z ↦ g (e.symm z)) (ball a t) :=
    hg.comp_continuousOn (e.continuousOn_symm.mono htar)
  have h1 : ∫ x in S, g x ∂V = ∫ x in S, g (e.symm (e x)) ∂V :=
    setIntegral_congr_fun hSo.measurableSet fun x hx ↦ by
      simp only [e.left_inv (hSs hx)]
  have h2 : AEStronglyMeasurable (fun z ↦ g (e.symm z)) ((V.restrict S).map e) := by
    rw [hmap]
    exact (hgc.aestronglyMeasurable measurableSet_ball).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [h1, ← integral_map heS h2, hmap,
    integral_withDensity_eq_integral_toReal_smul₀ hwm
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
  have hA : 0 < 𝒜.A := zero_lt_one.trans_le 𝒜.one_le_A
  have hw0 : 0 ≤ 𝒜.w j z := (inv_nonneg.2 hA.le).trans (𝒜.w_mem j z (hat hz)).1
  change (ENNReal.ofReal (𝒜.w j z)).toReal • g (e.symm z) = 𝒜.w j z * g (e.symm z)
  rw [ENNReal.toReal_ofReal hw0, smul_eq_mul]

end FM
