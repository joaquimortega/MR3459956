/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Big.Patch
public import FeketeManifolds.Geometry.Big.Jet
public import FeketeManifolds.Geometry.Big.Quotient
public import FeketeManifolds.Geometry.Sections
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The Siegel lemma argument

Let `σ` be a nonzero section of `Aᵐ⁰⁺¹`. If the dimension of the space of sections of `Lᵏ ⊗ Aᵐ⁰`
is larger than `C kⁿ⁻¹`, one of them vanishes to a high order along the zeros of `σ`; by the
Schwarz lemma it is divisible by `σ`. This gives a section of `Lᵏ ⊗ A⁻¹`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle TauCeti
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n m : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Cn n) X]
  [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] [PreconnectedSpace X]

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [PreconnectedSpace X] in
/-- The space of sections of a line bundle is finite dimensional. -/
theorem finiteDimensional_sections_of (E : HermitianLineBundle n X) :
    FiniteDimensional ℂ E.sections := by
  have : FiniteDimensional ℂ (E.sections.map E.valₗ) := E.isSectionSpace.finiteDimensional
  have hinj : Function.Injective (E.valₗ.domRestrict E.sections) := fun s t h ↦
    Subtype.ext (E.injOn_val s.property t.property h)
  let e : E.sections ≃ₗ[ℂ] E.sections.map E.valₗ :=
    (LinearEquiv.ofInjective _ hinj).trans
      (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict _ _))
  exact Module.Finite.equiv e.symm

variable {L A : HermitianLineBundle n X} {m₀ : ℕ} {σ : A.ι → X → ℂ}

omit [CompactSpace X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] in
private theorem sigma_ne_zero_on (hσ : σ ∈ (A.pow (m₀ + 1)).sections) (hσ0 : σ ≠ 0) (i : A.ι)
    (O : Set X) (hO : IsOpen O) (hne : O.Nonempty) (hOU : O ⊆ A.U i) : ∃ x ∈ O, σ i x ≠ 0 :=
  exists_ne_zero_of_mem_sections (A.pow (m₀ + 1)) hσ hσ0 hO hne (i := i) hOU

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] in
/-- Covers by Weierstrass polydiscs exist. -/
theorem exists_discCover (hn : n = m + 1) (hσ : σ ∈ (A.pow (m₀ + 1)).sections) (hσ0 : σ ≠ 0) :
    Nonempty (DiscCover m L A σ) := by
  have H : ∀ x : X, ∃ (iL : L.ι) (iA : A.ι) (P : Disc n m X),
      P.Fits (σ iA) (L.U iL ∩ A.U iA) ∧ 0 < P.R ∧ x ∈ P.dom (P.R / 2) := by
    intro x
    obtain ⟨iL, hiL⟩ := L.exists_mem_U x
    obtain ⟨iA, hiA⟩ := A.exists_mem_U x
    obtain ⟨P, hP⟩ := Disc.exists_fits hn (Ω := L.U iL ∩ A.U iA) (σ := σ iA)
      ((L.isOpen_U _).inter (A.isOpen_U _)) ((hσ.1 iA).mono inter_subset_right)
      (fun O hO hne hsub ↦ sigma_ne_zero_on hσ hσ0 iA O hO hne (hsub.trans inter_subset_right))
      ⟨hiL, hiA⟩
    exact ⟨iL, iA, P, hP⟩
  choose iL iA P hfit hR hx using H
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ (P x).dom ((P x).R / 2)) (fun x ↦ Disc.isOpen_dom _)
    (fun x _ ↦ mem_iUnion.2 ⟨x, hx x⟩)
  let a : Fin t.card → X := fun j ↦ t.equivFin.symm j
  refine ⟨⟨t.card, fun l ↦ P (a l), fun l ↦ iL (a l), fun l ↦ iA (a l), fun l ↦ hfit _,
    fun l ↦ hR _, fun x ↦ ?_⟩⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  exact ⟨t.equivFin ⟨y, hy⟩, by simpa [a] using hxy⟩

omit [IsManifold 𝓘(ℂ, Cn n) ∞ X] [PreconnectedSpace X] in
/-- A partition of unity subordinate to the half polydiscs. -/
private theorem exists_partition (C : DiscCover m L A σ) :
    ∃ χ : Fin C.M → X → ℝ, (∀ l, ContMDiff 𝓘(ℝ, Cn n) 𝓘(ℝ) ∞ (χ l)) ∧
      (∀ l x, 0 ≤ χ l x) ∧ (∀ x, ∑ l, χ l x = 1) ∧ ∀ l, tsupport (χ l) ⊆ C.D l := by
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Cn n) isClosed_univ
    (fun l ↦ C.D l) (fun l ↦ Disc.isOpen_dom _) fun x _ ↦ mem_iUnion.2 (C.cover x)
  refine ⟨fun l ↦ f l, fun l ↦ (f l).contMDiff, fun l x ↦ f.nonneg l x, fun x ↦ ?_, hf⟩
  rw [← finsum_eq_sum_of_fintype]
  exact f.sum_eq_one (mem_univ x)

/-- The local quotients: on each half polydisc `s` is within `N` of a multiple of `σ`. -/
def Close (C : DiscCover m L A σ) (s : L.ι × A.ι → X → ℂ) (N : ℝ) : Prop :=
  ∀ l, ∃ q : X → ℂ, MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ) q (C.D l) ∧
    ∀ x ∈ C.D l, ‖s (C.iL l, C.iA l) x - q x * σ (C.iA l) x‖ ≤ N

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [PreconnectedSpace X] in
/-- The patched function has small `∂̄`. -/
private theorem contDiffOn_patch {M : ℕ} {W : Set (Cn n)} (hW : IsOpen W)
    {χ : Fin M → Cn n → ℝ} (hχ : ∀ l, ContDiffOn ℝ ∞ (fun w ↦ (χ l w : ℂ)) W)
    {S : Fin M → Set (Cn n)} (h0 : ∀ l, ∀ z ∈ W, z ∉ S l → ∀ᶠ w in 𝓝 z, χ l w = 0)
    {F : Fin M → Cn n → ℂ}
    (hF : ∀ l, ∀ z ∈ W, z ∈ S l → ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (F l) w) :
    ContDiffOn ℝ ∞ (fun z ↦ ∑ l, (χ l z : ℂ) * F l z) W := by
  refine ContDiffOn.sum fun l _ z hz ↦ ContDiffAt.contDiffWithinAt ?_
  by_cases h : z ∈ S l
  · have h1 := (hχ l).contDiffAt (hW.mem_nhds hz)
    obtain ⟨V, hV, hVo, hzV⟩ := _root_.eventually_nhds_iff.1 (hF l z hz h)
    have h2 : DifferentiableOn ℂ (F l) V := fun w hw ↦ (hV w hw).differentiableWithinAt
    exact h1.mul ((contDiffOn_real_of_differentiableOn hVo h2).contDiffAt (hVo.mem_nhds hzV))
  · have h1 : (fun w ↦ (χ l w : ℂ) * F l w) =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [h0 l z hz h] with w hw
      simp [hw]
    exact contDiffAt_const.congr_of_eventuallyEq h1

/-- An entire function near the patched one, in `L²` with a Gaussian weight. -/
private theorem exists_entire_L2 {c : Cn n} {ρ δ E : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {W : Set (Cn n)} (hW : IsOpen W) (hWc : closedBall c (4 * ρ) ⊆ W) {g : Cn n → ℂ}
    (hg : ContDiffOn ℝ ∞ g W)
    (hdbar : ∀ z ∈ ball c (3 * ρ), ‖conjWirtingerDeriv g z‖ ≤ E * δ) :
    ∃ h : Cn n → ℂ, Differentiable ℂ h ∧
      ∫ z in ball c (2 * ρ), ‖g z - h z‖ ^ 2 * Real.exp (-‖z - c‖ ^ 2) ≤
        volume.real (ball c (3 * ρ)) * (E ^ 2 + 1) * δ ^ 2 := by
  have hψ : ContDiffOn ℝ ∞ (fun z : Cn n ↦ ‖z - c‖ ^ 2) W :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffOn
  obtain ⟨h, hhd, hh⟩ := exists_holomorphic_near (c := c) (ρ := ρ) (K := 1) (ε := δ ^ 2)
    hρ one_pos (by positivity) hW hWc hψ
    (fun z _ v ↦ by rw [one_mul, levi_norm_sq_sub]) hg
  refine ⟨h, hhd, ?_⟩
  rw [inv_one, one_mul] at hh
  refine hh.trans ((Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const
    (C := (E * δ) ^ 2 + δ ^ 2) (μ := volume) measure_ball_lt_top
    fun z hz ↦ ?_).trans (le_of_eq (by ring))))
  rw [Real.norm_of_nonneg (by positivity)]
  exact add_le_add ((mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2
    (neg_nonpos.2 (sq_nonneg _)))).trans (pow_le_pow_left₀ (norm_nonneg _) (hdbar z hz) 2))
    le_rfl

/-- From the `L²` bound to a pointwise bound, for a holomorphic function close to `g - h`. -/
private theorem setIntegral_sq_le {c z : Cn n} {ρ r δ K : ℝ} {f g h : Cn n → ℂ}
    (hsub : ball z r ⊆ ball c (2 * ρ)) (hg : ContinuousOn g (closedBall c (2 * ρ)))
    (hh : Continuous h)
    (hL2 : ∫ w in ball c (2 * ρ), ‖g w - h w‖ ^ 2 * Real.exp (-‖w - c‖ ^ 2) ≤ K * δ ^ 2)
    (hf : ∀ w ∈ ball z r, ‖f w‖ ≤ ‖g w - h w‖ + δ) :
    ∫ w in ball z r, ‖f w‖ ^ 2 ≤
      (2 * (Real.exp ((2 * ρ) ^ 2) * K) + 2 * volume.real (ball (0 : Cn n) r)) * δ ^ 2 := by
  have hcont : ContinuousOn (fun w ↦ ‖g w - h w‖) (closedBall c (2 * ρ)) :=
    (hg.sub hh.continuousOn).norm
  have hi1 : IntegrableOn (fun w ↦ ‖g w - h w‖ ^ 2) (ball c (2 * ρ)) :=
    ((hcont.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hi2 : IntegrableOn (fun w ↦ ‖g w - h w‖ ^ 2 * Real.exp (-‖w - c‖ ^ 2))
      (ball c (2 * ρ)) :=
    (((hcont.pow 2).mul (by fun_prop)).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have h1 : ∫ w in ball z r, ‖g w - h w‖ ^ 2 ≤ Real.exp ((2 * ρ) ^ 2) * (K * δ ^ 2) := by
    refine (setIntegral_mono_set hi1 (Eventually.of_forall fun w ↦ sq_nonneg _)
      (Eventually.of_forall hsub)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hL2 (Real.exp_nonneg _))
    rw [← integral_const_mul]
    refine setIntegral_mono_on hi1 (hi2.const_mul _) measurableSet_ball fun w hw ↦ ?_
    rw [mul_left_comm, ← Real.exp_add]
    refine le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp ?_)
    rw [mem_ball, dist_eq_norm] at hw
    nlinarith [norm_nonneg (w - c)]
  have hpt : ∀ w ∈ ball z r, ‖f w‖ ^ 2 ≤ 2 * ‖g w - h w‖ ^ 2 + 2 * δ ^ 2 := by
    intro w hw
    refine (pow_le_pow_left₀ (norm_nonneg _) (hf w hw) 2).trans ?_
    nlinarith [sq_nonneg (‖g w - h w‖ - δ)]
  have hi3 : IntegrableOn (fun w ↦ ‖g w - h w‖ ^ 2) (ball z r) := hi1.mono_set hsub
  have hc : IntegrableOn (fun _ : Cn n ↦ 2 * δ ^ 2) (ball z r) :=
    integrableOn_const measure_ball_lt_top.ne
  have h2 : ∫ w in ball z r, ‖f w‖ ^ 2 ≤
      2 * (∫ w in ball z r, ‖g w - h w‖ ^ 2) +
        volume.real (ball (0 : Cn n) r) * (2 * δ ^ 2) := by
    have hv : volume.real (ball z r) = volume.real (ball (0 : Cn n) r) := by
      simp only [measureReal_def, Measure.addHaar_ball_center]
    rw [← integral_const_mul, ← hv, ← smul_eq_mul (volume.real _), ← setIntegral_const,
      ← integral_add (hi3.const_mul 2) hc]
    exact integral_mono_of_nonneg (Eventually.of_forall fun w ↦ sq_nonneg _)
      ((hi3.const_mul 2).add hc) (ae_restrict_of_forall_mem measurableSet_ball hpt)
  refine h2.trans (le_of_le_of_eq (add_le_add_left (mul_le_mul_of_nonneg_left h1 zero_le_two)
    _) ?_)
  ring

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [PreconnectedSpace X] in
/-- **Patching in `ℂⁿ`.** Holomorphic functions on the pieces of a cover which differ by at most
`δ` on the overlaps are within `C δ` of one entire function on a smaller ball. -/
private theorem exists_entire_patch {M : ℕ} {c : Cn n} {ρ r₀ : ℝ} (hρ : 0 < ρ) (hr₀ : 0 < r₀)
    (hr₀ρ : r₀ ≤ ρ) {W : Set (Cn n)} (hW : IsOpen W) (hWc : closedBall c (4 * ρ) ⊆ W)
    {χ : Fin M → Cn n → ℝ} (hχ : ∀ l, ContDiffOn ℝ ∞ (fun w ↦ (χ l w : ℂ)) W)
    (hχ0 : ∀ l w, 0 ≤ χ l w) (hχ1 : ∀ w, ∑ l, χ l w = 1) {S : Fin M → Set (Cn n)}
    (h0 : ∀ l, ∀ z ∈ W, z ∉ S l → ∀ᶠ w in 𝓝 z, χ l w = 0) :
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ (F : Fin M → Cn n → ℂ) (δ : ℝ), 0 < δ →
      (∀ l, ∀ z ∈ W, z ∈ S l → ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (F l) w) →
      (∀ l₀ l, ∀ z ∈ closedBall c (4 * ρ), z ∈ S l₀ → z ∈ S l → ‖F l z - F l₀ z‖ ≤ δ) →
      ∃ h : Cn n → ℂ, Differentiable ℂ h ∧ ∀ z ∈ closedBall c ρ, ∀ l₀,
        (∀ w ∈ ball z r₀, w ∈ W ∧ w ∈ S l₀) → ‖F l₀ z - h z‖ ≤ C₄ * δ := by
  have hcb : closedBall c (3 * ρ) ⊆ closedBall c (4 * ρ) :=
    closedBall_subset_closedBall (by linarith)
  have hE : ∀ l, ∃ E : ℝ, ∀ z ∈ closedBall c (3 * ρ), ‖fderiv ℝ (fun w ↦ (χ l w : ℂ)) z‖ ≤ E :=
    fun l ↦ (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (((hχ l).continuousOn_fderiv_of_isOpen hW (by simp)).mono (hcb.trans hWc))
  choose E hE using hE
  set E₀ : ℝ := ∑ l, |E l|
  have hE₀0 : 0 ≤ E₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hEle : ∀ l, ∀ z ∈ closedBall c (3 * ρ), ‖fderiv ℝ (fun w ↦ (χ l w : ℂ)) z‖ ≤ E₀ :=
    fun l z hz ↦ ((hE l z hz).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun l ↦ |E l|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l))
  obtain ⟨Cs, hCs, hsup⟩ := exists_norm_le_of_integral_le n hr₀
  set K₁ : ℝ := volume.real (ball c (3 * ρ)) * ((M * E₀) ^ 2 + 1)
  set K₂ : ℝ := 2 * (Real.exp ((2 * ρ) ^ 2) * K₁) +
    2 * volume.real (ball (0 : Cn n) (r₀ / 2)) with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨Cs * √K₂, by positivity, fun F δ hδ hF hdiff ↦ ?_⟩
  set g : Cn n → ℂ := fun z ↦ ∑ l, (χ l z : ℂ) * F l z with hg
  have hgsm : ContDiffOn ℝ ∞ g W := contDiffOn_patch hW hχ h0 hF
  have hmem : ∀ l, ∀ z ∈ W, χ l z ≠ 0 → z ∈ S l := fun l z hz hne ↦ by
    by_contra h
    exact hne (h0 l z hz h).self_of_nhds
  have hχ1' : ∀ w, ∑ l, (χ l w : ℂ) = 1 := fun w ↦ by exact_mod_cast hχ1 w
  have hdbar : ∀ z ∈ ball c (3 * ρ), ‖conjWirtingerDeriv g z‖ ≤ (M * E₀) * δ := by
    intro z hz
    have hz4 : z ∈ closedBall c (4 * ρ) := hcb (ball_subset_closedBall hz)
    have hzW := hWc hz4
    obtain ⟨l₀, -, hl₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (s := Finset.univ) (f := fun l ↦ χ l z) (by rw [hχ1]; exact one_ne_zero)
    have hx₀ := hmem l₀ z hzW hl₀
    refine (norm_conjWirtingerDeriv_patch_le l₀ (Eventually.of_forall hχ1')
      (hF l₀ z hzW hx₀) hE₀0 hδ.le fun l ↦ ?_).trans_eq (by ring)
    by_cases h : z ∈ S l
    · exact Or.inr ⟨((hχ l).contDiffAt (hW.mem_nhds hzW)).differentiableAt (by simp),
        hEle l z (ball_subset_closedBall hz), hF l z hzW h, hdiff l₀ l z hz4 hx₀ h⟩
    · refine Or.inl ?_
      filter_upwards [h0 l z hzW h] with w hw
      simp [hw]
  obtain ⟨h, hhd, hL2⟩ := exists_entire_L2 hρ hδ hW hWc hgsm hdbar
  refine ⟨h, hhd, fun z hz l₀ hl₀ ↦ ?_⟩
  have hsub : ball z (r₀ / 2) ⊆ ball c (2 * ρ) := by
    refine ball_subset_ball' ?_
    rw [mem_closedBall] at hz
    linarith
  have hsubB : ∀ w ∈ ball c (2 * ρ), w ∈ closedBall c (4 * ρ) := fun w hw ↦
    closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hw)
  set f : Cn n → ℂ := fun w ↦ F l₀ w - h w with hf
  have hfd : DifferentiableOn ℂ f (ball z r₀) := fun w hw ↦
    ((hF l₀ w (hl₀ w hw).1 (hl₀ w hw).2).self_of_nhds.sub (hhd w)).differentiableWithinAt
  have hfg : ∀ w ∈ ball z (r₀ / 2), ‖f w‖ ≤ ‖g w - h w‖ + δ := by
    intro w hw
    have hw' : w ∈ ball z r₀ := ball_subset_ball (by linarith) hw
    have hw4 := hsubB w (hsub hw)
    have hgF : ‖g w - F l₀ w‖ ≤ δ := by
      have heq : g w - F l₀ w = ∑ l, (χ l w : ℂ) * (F l w - F l₀ w) := by
        simp only [hg, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hχ1', one_mul]
      have hle : ∀ l, ‖(χ l w : ℂ) * (F l w - F l₀ w)‖ ≤ χ l w * δ := by
        intro l
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ0 _ _)]
        rcases eq_or_ne (χ l w) 0 with hz0 | hz0
        · rw [hz0, zero_mul, zero_mul]
        exact mul_le_mul_of_nonneg_left
          (hdiff l₀ l w hw4 (hl₀ w hw').2 (hmem l w (hWc hw4) hz0)) (hχ0 _ _)
      rw [heq]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ ↦ hle l).trans_eq ?_)
      rw [← Finset.sum_mul, hχ1, one_mul]
    have : f w = (g w - h w) - (g w - F l₀ w) := by simp only [hf]; ring
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add_right hgF _)
  have hint : ∫ w in ball z (r₀ / 2), ‖f w‖ ^ 2 ≤ (√K₂ * δ) ^ 2 := by
    rw [mul_pow (√K₂), Real.sq_sqrt hK₂0, hK₂]
    exact setIntegral_sq_le hsub (hgsm.continuousOn.mono
      ((closedBall_subset_closedBall (by linarith)).trans hWc)) hhd.continuous hL2 hfg
  exact (hsup z f hfd (√K₂ * δ) (by positivity) hint).trans_eq (by ring)

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] in
/-- A uniform constant for the division by `σ` on the overlaps of the polydiscs. -/
private theorem exists_division_const (hn : n = m + 1) (hσ : σ ∈ (A.pow (m₀ + 1)).sections)
    (hσ0 : σ ≠ 0) (C : DiscCover m L A σ) {χ : Fin C.M → X → ℝ}
    (hχs : ∀ l, tsupport (χ l) ⊆ C.D l) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ l₀ l, ∀ f : X → ℂ,
      MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ) f (C.D l₀ ∩ C.D l) → ∀ M : ℝ, 0 ≤ M →
      (∀ x ∈ C.D l₀ ∩ C.D l, ‖f x * σ (C.iA l₀) x‖ ≤ M) →
      ∀ x ∈ tsupport (χ l₀) ∩ tsupport (χ l), ‖f x‖ ≤ K * M := by
  have hdiv : ∀ l₀ l : Fin C.M, ∃ K : ℝ, 0 ≤ K ∧ ∀ f : X → ℂ,
      MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ) f (C.D l₀ ∩ C.D l) → ∀ M : ℝ, 0 ≤ M →
      (∀ x ∈ C.D l₀ ∩ C.D l, ‖f x * σ (C.iA l₀) x‖ ≤ M) →
      ∀ x ∈ tsupport (χ l₀) ∩ tsupport (χ l), ‖f x‖ ≤ K * M := by
    intro l₀ l
    have hsub : C.D l₀ ∩ C.D l ⊆ A.U (C.iA l₀) := fun x hx ↦ (C.D_subset l₀ hx.1).2
    exact Disc.exists_norm_le_of_norm_mul_le hn (Ω := C.D l₀ ∩ C.D l) (σ := σ (C.iA l₀))
      ((Disc.isOpen_dom _).inter (Disc.isOpen_dom _)) ((hσ.1 _).mono hsub)
      (fun O hO hne hO' ↦ sigma_ne_zero_on hσ hσ0 _ O hO hne (hO'.trans hsub))
      ((isClosed_tsupport _).isCompact.inter (isClosed_tsupport _).isCompact)
      (inter_subset_inter (hχs l₀) (hχs l))
  choose K hK0 hK using hdiv
  have hKle : ∀ l₀ l, K l₀ l ≤ ∑ l₀, ∑ l, K l₀ l := fun l₀ l ↦
    (Finset.single_le_sum (f := fun l ↦ K l₀ l) (fun _ _ ↦ hK0 _ _) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun l₀ ↦ ∑ l, K l₀ l)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hK0 _ _) (Finset.mem_univ l₀))
  refine ⟨∑ l₀, ∑ l, K l₀ l, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hK0 _ _,
    fun l₀ l f hf M hM h x hx ↦ ?_⟩
  exact (hK l₀ l f hf M hM h x hx).trans (mul_le_mul_of_nonneg_right (hKle l₀ l) hM)

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [PreconnectedSpace X] in
omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] in
/-- The local quotients, read in the frame of the polydisc `i`, almost agree on the overlaps. -/
private theorem norm_quotient_sub_le (hσ : σ ∈ (A.pow (m₀ + 1)).sections)
    (C : DiscCover m L A σ) (i : Fin C.M) {χ : Fin C.M → X → ℝ}
    (hχs : ∀ l, tsupport (χ l) ⊆ C.D l) {G K : ℝ} (hG1 : 1 ≤ G)
    (hG : ∀ i j, ∀ x ∈ C.B i, x ∈ C.B j → ‖L.g (C.iL i) (C.iL j) x‖ ≤ G ∧
      ‖A.g (C.iA i) (C.iA j) x‖ ≤ G)
    (hK : ∀ l₀ l, ∀ f : X → ℂ,
      MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ) f (C.D l₀ ∩ C.D l) → ∀ M : ℝ, 0 ≤ M →
      (∀ x ∈ C.D l₀ ∩ C.D l, ‖f x * σ (C.iA l₀) x‖ ≤ M) →
      ∀ x ∈ tsupport (χ l₀) ∩ tsupport (χ l), ‖f x‖ ≤ K * M)
    {k : ℕ} {s : L.ι × A.ι → X → ℂ} (hs : s ∈ ((L.pow k).tensor (A.pow m₀)).sections) {N : ℝ}
    (hN : 0 < N) {q : Fin C.M → X → ℂ}
    (hq : ∀ l, MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ) (q l) (C.D l))
    (hqs : ∀ l, ∀ x ∈ C.D l, ‖s (C.iL l, C.iA l) x - q l x * σ (C.iA l) x‖ ≤ N)
    (l₀ l : Fin C.M) (x : X) (hx : x ∈ tsupport (χ l₀) ∩ tsupport (χ l)) (hxB : x ∈ C.B i) :
    ‖q l x * C.trans k i l x - q l₀ x * C.trans k i l₀ x‖ ≤
      2 * K * G ^ (m₀ + 1) * (G ^ 2) ^ k * N := by
  have hxi : x ∈ C.Ω i := C.B_subset i hxB
  set f : X → ℂ := fun y ↦ q l₀ y - q l y * C.trans k l₀ l y with hf
  have hΩ : C.D l₀ ∩ C.D l ⊆ C.Ω l₀ ∩ C.Ω l :=
    inter_subset_inter (C.D_subset l₀) (C.D_subset l)
  have hfd : MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ) f (C.D l₀ ∩ C.D l) :=
    ((hq l₀).mono inter_subset_left).sub
      (((hq l).mono inter_subset_right).mul ((C.mdifferentiableOn_trans k l₀ l).mono hΩ))
  have hfσ : ∀ y ∈ C.D l₀ ∩ C.D l, ‖f y * σ (C.iA l₀) y‖ ≤ 2 * (G ^ k * G ^ m₀) * N := by
    intro y hy
    have hy' := hΩ hy
    have h1 := hqs l₀ y hy.1
    have h2 := hqs l y hy.2
    have h3 := C.sub_trans_mul hσ hs hy'.1 hy'.2 (q l y)
    have h4 : f y * σ (C.iA l₀) y =
        C.gE k m₀ l₀ l y * (s (C.iL l, C.iA l) y - q l y * σ (C.iA l) y) -
          (s (C.iL l₀, C.iA l₀) y - q l₀ y * σ (C.iA l₀) y) := by
      simp only [hf]
      linear_combination h3
    have hg := hG l₀ l y (C.D_subset_B _ hy.1) (C.D_subset_B _ hy.2)
    have hgE : ‖C.gE k m₀ l₀ l y‖ ≤ G ^ k * G ^ m₀ := by
      rw [DiscCover.gE, norm_mul, norm_pow, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hg.1 _)
        (pow_le_pow_left₀ (norm_nonneg _) hg.2 _) (by positivity) (by positivity)
    have h1G : 1 ≤ G ^ k * G ^ m₀ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hG1)
      (one_le_pow₀ hG1)
    rw [h4]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have := mul_le_mul hgE h2 (norm_nonneg _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h1G hN.le]
  have hf' := hK l₀ l f hfd _ (by positivity) hfσ x hx
  have hxl₀ : x ∈ C.Ω l₀ := C.D_subset l₀ (hχs l₀ hx.1)
  have hxl : x ∈ C.Ω l := C.D_subset l (hχs l hx.2)
  have heq : q l x * C.trans k i l x - q l₀ x * C.trans k i l₀ x =
      -(C.trans k i l₀ x * f x) := by
    rw [← C.trans_mul_trans k hxi hxl₀ hxl, hf]
    ring
  have htr : ‖C.trans k i l₀ x‖ ≤ G ^ k * G := by
    have hxB₀ : x ∈ C.B l₀ := C.D_subset_B _ (hχs l₀ hx.1)
    rw [DiscCover.trans, norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hG i l₀ x hxB hxB₀).1 _)
      (hG l₀ i x hxB₀ hxB).2 (norm_nonneg _) (by positivity)
  rw [heq, norm_neg, norm_mul]
  refine (mul_le_mul htr hf' (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [← pow_mul, pow_succ, two_mul k, pow_add]
  ring

omit [IsManifold 𝓘(ℂ, Cn n) ∞ X] [PreconnectedSpace X] in
omit [CompactSpace X] [ChartedSpace (Cn n) X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] in
/-- A Lebesgue number for a partition of unity read in a chart. -/
private theorem exists_lebesgue {M : ℕ} {e : OpenPartialHomeomorph X (Cn n)} {W : Set (Cn n)}
    (hW : IsOpen W) (hWe : W ⊆ e.target) {χ : Fin M → X → ℝ} (hχ : ∀ l, Continuous (χ l))
    (hχ1 : ∀ x, ∑ l, χ l x = 1) {c : Cn n} {ρ : ℝ} (hρ : 0 < ρ) (hcW : closedBall c ρ ⊆ W) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ ρ ∧ ∀ z ∈ closedBall c ρ, ∃ l,
      ∀ w ∈ ball z r₀, w ∈ W ∧ χ l (e.symm w) ≠ 0 := by
  have ho : ∀ l, IsOpen (W ∩ {w | χ l (e.symm w) ≠ 0}) := by
    intro l
    have : W ∩ {w | χ l (e.symm w) ≠ 0} = W ∩ (e.target ∩ e.symm ⁻¹' {x | χ l x ≠ 0}) := by
      ext w
      exact ⟨fun h ↦ ⟨h.1, hWe h.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
    rw [this]
    exact hW.inter (e.isOpen_inter_preimage_symm (isOpen_ne.preimage (hχ l)))
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall c ρ) ho
    fun z hz ↦ by
      obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (s := Finset.univ) (f := fun l ↦ χ l (e.symm z)) (by rw [hχ1]; exact one_ne_zero)
      exact mem_iUnion.2 ⟨l, hcW hz, hl⟩
  refine ⟨min δ ρ, lt_min hδ hρ, min_le_right _ _, fun z hz ↦ ?_⟩
  obtain ⟨l, hl⟩ := h z hz
  exact ⟨l, (ball_subset_ball (min_le_left _ _)).trans hl⟩

omit [CompactSpace X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] [PreconnectedSpace X] in
/-- The local quotients are holomorphic in the chart. -/
private theorem eventually_differentiableAt_quotient (C : DiscCover m L A σ) (i l : Fin C.M)
    {e : OpenPartialHomeomorph X (Cn n)} (heat : e ∈ atlas (Cn n) X) {q : X → ℂ}
    (hq : MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ) q (C.D l)) (k : ℕ) {z : Cn n}
    (hz : z ∈ e.target ∩ e.symm ⁻¹' C.Ω i) (hzD : e.symm z ∈ C.D l) :
    ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (fun w ↦ q (e.symm w) * C.trans k i l (e.symm w)) w := by
  have hUo : IsOpen (C.D l ∩ C.Ω i) := (Disc.isOpen_dom _).inter (C.isOpen_Ω i)
  have hH : MDifferentiableOn 𝓘(ℂ, Cn n) 𝓘(ℂ) (fun x ↦ q x * C.trans k i l x)
      (C.D l ∩ C.Ω i) := by
    have h : C.D l ∩ C.Ω i ⊆ C.Ω i ∩ C.Ω l := fun x hx ↦ ⟨hx.2, C.D_subset l hx.1⟩
    exact (hq.mono inter_subset_left).mul ((C.mdifferentiableOn_trans k i l).mono h)
  have hd := differentiableOn_comp_symm hH heat
  have hopen := e.isOpen_inter_preimage_symm hUo
  filter_upwards [hopen.mem_nhds ⟨hz.1, hzD, hz.2⟩] with w hw
  exact hd.differentiableAt (hopen.mem_nhds hw)

/-- **The patching lemma.** -/
private theorem exists_entire_near (hn : n = m + 1) (hσ : σ ∈ (A.pow (m₀ + 1)).sections)
    (hσ0 : σ ≠ 0) (C : DiscCover m L A σ) (i : Fin C.M) :
    ∃ C₃ G : ℝ, 0 ≤ C₃ ∧ 1 ≤ G ∧ ∀ (k : ℕ) (s : L.ι × A.ι → X → ℂ),
      s ∈ ((L.pow k).tensor (A.pow m₀)).sections → ∀ N : ℝ, 0 < N → Close C s N →
      ∃ h : Cn n → ℂ, Differentiable ℂ h ∧
        ∀ p ∈ closedBall (0 : Fin m → ℂ) (C.P i).R ×ˢ closedBall (0 : ℂ) (C.P i).δ,
          ‖s (C.iL i, C.iA i) ((C.P i).pt p) -
            h ((C.P i).coord p) * σ (C.iA i) ((C.P i).pt p)‖ ≤ C₃ * G ^ k * N := by
  classical
  set P := C.P i
  have hfit := C.fits i
  obtain ⟨χ, hχ, hχ0, hχ1, hχs⟩ := exists_partition C
  obtain ⟨G, hG1, hG⟩ := C.exists_bound_g
  obtain ⟨K, hK0, hK⟩ := exists_division_const hn hσ hσ0 C hχs
  set D₀ : ℝ := 2 * K * G ^ (m₀ + 1) with hD₀
  have hD₀0 : 0 ≤ D₀ := by
    have := zero_le_one.trans hG1
    positivity
  set e := P.e
  have heat : e ∈ atlas (Cn n) X := chart_mem_atlas _ _
  -- the open set of the frame, in the chart
  set W : Set (Cn n) := e.target ∩ e.symm ⁻¹' C.Ω i
  have hWo : IsOpen W := e.isOpen_inter_preimage_symm (C.isOpen_Ω i)
  have hWc : closedBall P.c (4 * P.ρ) ⊆ W := fun z hz ↦ ⟨hfit.sub hz, hfit.symm_mem z hz⟩
  have hχsm : ∀ l, ContDiffOn ℝ ∞ (fun w ↦ (χ l (e.symm w) : ℂ)) W := by
    intro l
    have hsymm : ContMDiffOn 𝓘(ℝ, Cn n) 𝓘(ℝ, Cn n) ∞ e.symm e.target :=
      contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
        (chart_mem_atlas (Cn n) P.a))
    have h := ((hχ l).comp_contMDiffOn hsymm).contDiffOn
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn h).mono inter_subset_left
  have h0 : ∀ l, ∀ z ∈ W, z ∉ e.symm ⁻¹' tsupport (χ l) → ∀ᶠ w in 𝓝 z, χ l (e.symm w) = 0 :=
    fun l z hz h ↦ (e.continuousAt_symm hz.1).preimage_mem_nhds
      (notMem_tsupport_iff_eventuallyEq.1 h)
  obtain ⟨r₀, hr₀, hr₀ρ, hleb⟩ := exists_lebesgue (e := e) (W := W) hWo inter_subset_left
    (fun l ↦ (hχ l).continuous) hχ1 (c := P.c) hfit.ρ_pos
    ((closedBall_subset_closedBall (by linarith [hfit.ρ_pos])).trans hWc)
  obtain ⟨C₄, hC₄, hpatch⟩ := exists_entire_patch hfit.ρ_pos hr₀ hr₀ρ hWo hWc hχsm
    (fun l w ↦ hχ0 l _) (fun w ↦ hχ1 _) (S := fun l ↦ e.symm ⁻¹' tsupport (χ l)) h0
  obtain ⟨S, hS⟩ := (C.isCompact_B i).exists_bound_of_continuousOn
    (f := σ (C.iA i)) ((hσ.1 _).continuousOn.mono ((C.B_subset i).trans inter_subset_right))
  refine ⟨G ^ m₀ + C₄ * (D₀ + 1) * |S|, G ^ 2,
    add_nonneg (pow_nonneg (zero_le_one.trans hG1) _)
      (mul_nonneg (mul_nonneg hC₄ (by linarith)) (abs_nonneg _)),
    one_le_pow₀ hG1, fun k s hs N hN hclose ↦ ?_⟩
  choose q hq hqs using hclose
  set Q : ℝ := (G ^ 2) ^ k with hQ
  have hQ1 : 1 ≤ Q := one_le_pow₀ (one_le_pow₀ hG1)
  have hQN : 0 < Q * N := mul_pos (one_pos.trans_le hQ1) hN
  have hGk : G ^ k * G ^ m₀ ≤ G ^ m₀ * Q := by
    have := zero_le_one.trans hG1
    rw [mul_comm, hQ, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG1 (by omega)) (by positivity)
  set F : Fin C.M → Cn n → ℂ := fun l z ↦ q l (e.symm z) * C.trans k i l (e.symm z) with hF
  have hFd : ∀ l, ∀ z ∈ W, z ∈ e.symm ⁻¹' tsupport (χ l) →
      ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (F l) w := fun l z hz hzD ↦
    eventually_differentiableAt_quotient C i l heat (hq l) k hz (hχs l hzD)
  obtain ⟨h, hhd, hh⟩ := hpatch F ((D₀ + 1) * (Q * N)) (mul_pos (by linarith) hQN) hFd
    fun l₀ l z hz h₀ h₁ ↦ by
      refine (norm_quotient_sub_le hσ C i hχs hG1 hG hK hs hN hq hqs l₀ l _ ⟨h₀, h₁⟩
        ⟨z, hz, rfl⟩).trans ?_
      rw [← hD₀, ← hQ, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hQN.le
  refine ⟨h, hhd, fun p hp ↦ ?_⟩
  set z := P.coord p
  have hzρ : z ∈ closedBall P.c P.ρ := ball_subset_closedBall (hfit.mem_ball p hp)
  have hz4 : z ∈ closedBall P.c (4 * P.ρ) := hfit.coord_mem hp
  obtain ⟨l₀, hl₀⟩ := hleb z hzρ
  have hx₀ : ∀ w ∈ ball z r₀, w ∈ W ∧ w ∈ e.symm ⁻¹' tsupport (χ l₀) :=
    fun w hw ↦ ⟨(hl₀ w hw).1, subset_tsupport _ (hl₀ w hw).2⟩
  have hfz := hh z hzρ l₀ hx₀
  set x := P.pt p
  have hxz : e.symm z = x := rfl
  have hxB : x ∈ C.B i := ⟨z, hz4, rfl⟩
  have hxD : x ∈ C.D l₀ := hxz ▸ hχs l₀ (hx₀ z (mem_ball_self hr₀)).2
  have h1 : ‖s (C.iL i, C.iA i) x - F l₀ z * σ (C.iA i) x‖ ≤ G ^ m₀ * Q * N := by
    have := C.sub_trans_mul hσ hs (C.B_subset i hxB) (C.D_subset l₀ hxD) (q l₀ x)
    simp only [hF, hxz]
    rw [this, norm_mul]
    have hg := hG i l₀ x hxB (C.D_subset_B _ hxD)
    have hgE : ‖C.gE k m₀ i l₀ x‖ ≤ G ^ m₀ * Q := by
      have := zero_le_one.trans hG1
      rw [DiscCover.gE, norm_mul, norm_pow, norm_pow]
      exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hg.1 _)
        (pow_le_pow_left₀ (norm_nonneg _) hg.2 _) (by positivity) (by positivity)).trans hGk
    have := zero_le_one.trans hG1
    exact mul_le_mul hgE (hqs l₀ x hxD) (norm_nonneg _) (by positivity)
  have hσS : ‖σ (C.iA i) x‖ ≤ |S| := (hS x hxB).trans (le_abs_self _)
  have heq : s (C.iL i, C.iA i) x - h z * σ (C.iA i) x =
      (s (C.iL i, C.iA i) x - F l₀ z * σ (C.iA i) x) + (F l₀ z - h z) * σ (C.iA i) x := by
    ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add h1 (mul_le_mul hfz hσS (norm_nonneg _)
    (mul_nonneg hC₄ (mul_pos (by linarith) hQN).le))).trans (le_of_eq ?_)
  ring

namespace DiscCover

variable (C : DiscCover m L A σ)

/-- The values of `s` in the frames of the polydisc `i`, in its coordinates. -/
def locFun (s : L.ι × A.ι → X → ℂ) (i : Fin C.M) : (Fin m → ℂ) × ℂ → ℂ :=
  s (C.iL i, C.iA i) ∘ (C.P i).pt

/-- The section `σ` in the coordinates of the polydisc `i`. -/
def locSig (i : Fin C.M) : (Fin m → ℂ) × ℂ → ℂ := σ (C.iA i) ∘ (C.P i).pt

/-- The degree of the Weierstrass polynomial on the polydisc `i`. -/
def deg (i : Fin C.M) : ℕ := Weierstrass.degree (C.locSig i) (C.P i).δ

/-- The coefficients of the remainder of `s` on the polydisc `i`. -/
def coeffs (s : L.ι × A.ι → X → ℂ) (i : Fin C.M) (j : ℕ) : (Fin m → ℂ) → ℂ :=
  Weierstrass.remCoeff (C.locSig i) (C.P i).δ (C.locFun s i) j

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
    [PreconnectedSpace X] in
/-- Each member of the cover is a Weierstrass polydisc for `σ`. -/
theorem polydisc (i : Fin C.M) : Weierstrass.IsPolydisc (C.locSig i) (C.P i).R (C.P i).δ :=
  (C.fits i).poly

omit [CompactSpace X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] [PreconnectedSpace X] in
/-- A section is holomorphic in the coordinates of a polydisc. -/
theorem hol_locFun {k m₀ : ℕ} {s : L.ι × A.ι → X → ℂ}
    (hs : s ∈ ((L.pow k).tensor (A.pow m₀)).sections) (i : Fin C.M) :
    Weierstrass.Hol (C.P i).R (C.P i).δ (C.locFun s i) :=
  (C.fits i).hol_comp (hs.1 (C.iL i, C.iA i)) (C.isOpen_Ω i) (C.fits i).symm_mem

omit [CompactSpace X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] [PreconnectedSpace X] in
/-- The coefficients of the remainders are analytic. -/
theorem analyticAt_coeffs {k m₀ : ℕ} {s : L.ι × A.ι → X → ℂ}
    (hs : s ∈ ((L.pow k).tensor (A.pow m₀)).sections) (i : Fin C.M) (j : ℕ) {z : Fin m → ℂ}
    (hz : z ∈ closedBall (0 : Fin m → ℂ) (C.P i).R) : AnalyticAt ℂ (C.coeffs s i j) z :=
  Weierstrass.analyticAt_remCoeff (C.polydisc i) (C.hol_locFun hs i) j hz

/-- The linear conditions: the jets of order `< T` of all the coefficients of the remainders. -/
def jetMap (k m₀ T : ℕ) : ((L.pow k).tensor (A.pow m₀)).sections →ₗ[ℂ]
    ∀ i : Fin C.M, Fin (C.deg i) → polySpace m T where
  toFun s i j := ⟨jet T (C.coeffs s.val i j), jet_mem _ _⟩
  map_add' s t := by
    funext i j
    refine Subtype.ext ?_
    change jet T (C.coeffs (s.val + t.val) i j) = jet T (C.coeffs s.val i j) + jet T (C.coeffs
        t.val i j)
    have h0 : (0 : Fin m → ℂ) ∈ closedBall (0 : Fin m → ℂ) (C.P i).R :=
      mem_closedBall_self (C.R_pos i).le
    rw [← jet_add T (C.analyticAt_coeffs s.property i j h0) (C.analyticAt_coeffs t.property i j h0)]
    refine jet_congr T ?_
    filter_upwards [closedBall_mem_nhds (0 : Fin m → ℂ) (C.R_pos i)] with z hz
    exact Weierstrass.remCoeff_add (C.polydisc i) (C.hol_locFun s.property i) (C.hol_locFun
        t.property i) j hz
  map_smul' c s := by
    funext i j
    refine Subtype.ext ?_
    change jet T (C.coeffs (c • s.val) i j) = c • jet T (C.coeffs s.val i j)
    have h0 : (0 : Fin m → ℂ) ∈ closedBall (0 : Fin m → ℂ) (C.P i).R :=
      mem_closedBall_self (C.R_pos i).le
    rw [← jet_smul T c (C.analyticAt_coeffs s.property i j h0)]
    congr 1
    funext z
    exact Weierstrass.remCoeff_smul c (C.locFun s.val i) j z

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [PreconnectedSpace X] in
/-- The conditions are few. -/
theorem exists_ne_zero_jetMap_eq_zero {k m₀ T : ℕ}
    (h : (∑ i, C.deg i) * T ^ m < finrank ℂ ((L.pow k).tensor (A.pow m₀)).sections) :
    ∃ s : ((L.pow k).tensor (A.pow m₀)).sections, s ≠ 0 ∧ C.jetMap k m₀ T s = 0 := by
  have := finiteDimensional_sections_of ((L.pow k).tensor (A.pow m₀))
  have hr : finrank ℂ (∀ i : Fin C.M, Fin (C.deg i) → polySpace m T) ≤
      (∑ i, C.deg i) * T ^ m := by
    rw [finrank_pi_fintype, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_le_mul_left _ (finrank_polySpace_le m T)
  obtain ⟨s, hs, hs0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := C.jetMap k m₀ T) (hr.trans_lt h))
  exact ⟨s, hs0, hs⟩

end DiscCover

omit [CompactSpace X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] [PreconnectedSpace X] in
/-- One step of the contraction: the Schwarz lemma improves the bound of the local quotients. -/
private theorem close_half (C : DiscCover m L A σ) {k m₀ T : ℕ} {s : L.ι × A.ι → X → ℂ}
    (hs : s ∈ ((L.pow k).tensor (A.pow m₀)).sections)
    (hj : ∀ i (j : Fin (C.deg i)), jet T (C.coeffs s i j) = 0) {N : ℝ}
    (B : Fin C.M → ℝ) (hB0 : ∀ i, 0 ≤ B i)
    (hB : ∀ i (j : Fin (C.deg i)), ∀ z ∈ closedBall (0 : Fin m → ℂ) (C.P i).R,
      ‖C.coeffs s i j z‖ ≤ B i)
    (hsmall : ∀ i, (C.deg i * max 1 (C.P i).δ ^ C.deg i) * (B i * (1 / 2) ^ T) ≤ N) :
    Close C s N := by
  intro i
  obtain ⟨q, hq, hdiv⟩ := Weierstrass.exists_div (C.polydisc i) (C.hol_locFun hs i)
  have hR := C.R_pos i
  have hhalf : ball (0 : Fin m → ℂ) ((C.P i).R / 2) ⊆ ball 0 (C.P i).R :=
    ball_subset_ball (by linarith)
  refine ⟨q ∘ (C.P i).inv,
    Disc.mdifferentiableOn_comp_inv fun p hp ↦ hq p ⟨hhalf hp.1, hp.2⟩, fun x hx ↦ ?_⟩
  set p := (C.P i).inv x
  have hpR : p ∈ ball (0 : Fin m → ℂ) (C.P i).R ×ˢ ball (0 : ℂ) (C.P i).δ :=
    ⟨hhalf hx.2.1, hx.2.2⟩
  have hpx : (C.P i).pt p = x := Disc.pt_inv hx.1
  have h := hdiv p hpR
  simp only [DiscCover.locFun, DiscCover.locSig, Function.comp_apply, hpx] at h
  change ‖s (C.iL i, C.iA i) x - q p * σ (C.iA i) x‖ ≤ N
  rw [h, add_sub_cancel_left]
  refine le_trans ?_ (hsmall i)
  have hterm : ∀ j ∈ Finset.range (C.deg i), ‖C.coeffs s i j p.1 * p.2 ^ j‖ ≤
      max 1 (C.P i).δ ^ C.deg i * (B i * (1 / 2) ^ T) := by
    intro j hj'
    have hjd : j < C.deg i := Finset.mem_range.1 hj'
    have hz : ‖p.1‖ < (C.P i).R / 2 := mem_ball_zero_iff.1 hx.2.1
    have h1 : ‖C.coeffs s i j p.1‖ ≤ B i * (1 / 2) ^ T := by
      refine (norm_le_of_jet_eq_zero (R := (C.P i).R) (M := B i)
        (fun z hz ↦ C.analyticAt_coeffs hs i j hz) (hB i ⟨j, hjd⟩) (hj i ⟨j, hjd⟩)
        (by linarith)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _)
          (hB0 i))
      rw [div_le_iff₀ hR]
      linarith
    have h2 : ‖p.2 ^ j‖ ≤ max 1 (C.P i).δ ^ C.deg i := by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) ((mem_ball_zero_iff.1 hx.2.2).le.trans
        (le_max_right _ _)) _).trans (pow_le_pow_right₀ (le_max_left _ _) hjd.le)
    rw [norm_mul, mul_comm (max 1 (C.P i).δ ^ C.deg i)]
    exact mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (hB0 i) (by positivity))
  change ‖∑ j ∈ Finset.range (C.deg i), C.coeffs s i j p.1 * p.2 ^ j‖ ≤ _
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

omit [CompactSpace X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] [PreconnectedSpace X] in
/-- Iterating the contraction shows that all the remainders vanish. -/
private theorem coeffs_eq_zero (C : DiscCover m L A σ) {k m₀ T : ℕ} {s : L.ι × A.ι → X → ℂ}
    (hs : s ∈ ((L.pow k).tensor (A.pow m₀)).sections)
    (hj : ∀ i (j : Fin (C.deg i)), jet T (C.coeffs s i j) = 0) {K Z N₀ : ℝ} (hN₀ : 0 < N₀)
    (hK : 0 ≤ K) (hZ : ∀ i, C.deg i * max 1 (C.P i).δ ^ C.deg i ≤ Z)
    (hfac : Z * (K * (1 / 2) ^ T) ≤ 1 / 2)
    (hbound : ∀ N : ℝ, 0 < N → Close C s N → ∀ i (j : ℕ),
      ∀ z ∈ closedBall (0 : Fin m → ℂ) (C.P i).R, ‖C.coeffs s i j z‖ ≤ K * N)
    (hinit : ∀ i, ∀ x ∈ C.D i, ‖s (C.iL i, C.iA i) x‖ ≤ N₀) :
    ∀ i (j : ℕ), ∀ z ∈ closedBall (0 : Fin m → ℂ) (C.P i).R, C.coeffs s i j z = 0 := by
  have hiter : ∀ t : ℕ, Close C s (N₀ / 2 ^ t) := by
    intro t
    induction t with
    | zero =>
      intro i
      refine ⟨0, mdifferentiableOn_const, fun x hx ↦ ?_⟩
      rw [Pi.zero_apply, zero_mul, sub_zero, pow_zero, div_one]
      exact hinit i x hx
    | succ t ih =>
      have hN : 0 < N₀ / 2 ^ t := by positivity
      refine close_half C hs hj (fun _ ↦ K * (N₀ / 2 ^ t))
        (fun _ ↦ mul_nonneg hK hN.le) (fun i j z hz ↦ hbound _ hN ih i j z hz) fun i ↦ ?_
      have h1 : (C.deg i * max 1 (C.P i).δ ^ C.deg i) * (K * (N₀ / 2 ^ t) * (1 / 2) ^ T) ≤
          (Z * (K * (1 / 2) ^ T)) * (N₀ / 2 ^ t) := by
        refine (mul_le_mul_of_nonneg_right (hZ i)
          (mul_nonneg (mul_nonneg hK hN.le) (by positivity))).trans_eq ?_
        ring
      refine h1.trans ((mul_le_mul_of_nonneg_right hfac hN.le).trans_eq ?_)
      rw [pow_succ]
      ring
  intro i j z hz
  have hlim : Tendsto (fun t : ℕ ↦ K * (N₀ / 2 ^ t)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (K * N₀)
    rw [mul_zero] at this
    refine this.congr fun t ↦ ?_
    rw [div_pow, one_pow]
    ring
  have := ge_of_tendsto' hlim fun t ↦ hbound _ (by positivity) (hiter t) i j z hz
  exact norm_le_zero_iff.1 this

omit [CompactSpace X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] in
/-- If all the remainders of a nonzero section vanish, it is divisible by `σ`. -/
private theorem exists_section_of_coeffs_eq_zero (hσ : σ ∈ (A.pow (m₀ + 1)).sections)
    (hσ0 : σ ≠ 0) (C : DiscCover m L A σ) {k : ℕ} {s : L.ι × A.ι → X → ℂ}
    (hs : s ∈ ((L.pow k).tensor (A.pow m₀)).sections) (hs0 : s ≠ 0)
    (h0 : ∀ i (j : ℕ), ∀ z ∈ closedBall (0 : Fin m → ℂ) (C.P i).R, C.coeffs s i j z = 0) :
    ∃ τ ∈ ((L.pow k).tensor A.dual).sections, τ ≠ 0 := by
  refine exists_quotient_section L A k m₀ hσ hσ0 hs hs0 fun x ↦ ?_
  obtain ⟨i, hi⟩ := C.cover x
  obtain ⟨q, hq, hdiv⟩ := Weierstrass.exists_div (C.polydisc i) (C.hol_locFun hs i)
  have hhalf : ball (0 : Fin m → ℂ) ((C.P i).R / 2) ⊆ ball 0 (C.P i).R :=
    ball_subset_ball (by linarith [C.R_pos i])
  refine ⟨C.D i, C.iL i, C.iA i, q ∘ (C.P i).inv, Disc.isOpen_dom _, hi, C.D_subset i,
    Disc.mdifferentiableOn_comp_inv fun p hp ↦ hq p ⟨hhalf hp.1, hp.2⟩, fun y hy ↦ ?_⟩
  set p := (C.P i).inv y
  have h := hdiv p ⟨hhalf hy.2.1, hy.2.2⟩
  have hpy : (C.P i).pt p = y := Disc.pt_inv hy.1
  have h0 : ∑ j ∈ Finset.range (C.deg i), C.coeffs s i j p.1 * p.2 ^ j = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [h0 i j p.1 (ball_subset_closedBall (hhalf hy.2.1)), zero_mul]
  change _ = _ + ∑ j ∈ Finset.range (C.deg i), C.coeffs s i j p.1 * p.2 ^ j at h
  rw [h0, add_zero] at h
  simpa only [DiscCover.locFun, DiscCover.locSig, Function.comp_apply, hpy] using h

/-- **The Siegel lemma argument.** If the space of sections of `Lᵏ ⊗ Aᵐ⁰` has dimension larger
than `C kⁿ⁻¹`, then `Lᵏ ⊗ A⁻¹` has a nonzero section. -/
theorem exists_section_of_finrank (hn : n = m + 1) (hσ : σ ∈ (A.pow (m₀ + 1)).sections)
    (hσ0 : σ ≠ 0) : ∃ Cd : ℕ, ∀ k : ℕ, 1 ≤ k →
      Cd * k ^ m < finrank ℂ ((L.pow k).tensor (A.pow m₀)).sections →
        ∃ τ ∈ ((L.pow k).tensor A.dual).sections, τ ≠ 0 := by
  classical
  obtain ⟨C⟩ := exists_discCover (L := L) hn hσ hσ0
  choose C₃ G hC₃ hG hpatch using fun i ↦ exists_entire_near hn hσ hσ0 C i
  choose CW hCW hW using fun i ↦ Weierstrass.exists_norm_remCoeff_le (C.polydisc i)
  -- the constants
  set Gs : ℝ := 1 + ∑ i, G i
  have hG0 : ∀ i, 0 ≤ G i := fun i ↦ zero_le_one.trans (hG i)
  have hGle : ∀ i, G i ≤ Gs := fun i ↦ by
    have := Finset.single_le_sum (f := G) (fun i _ ↦ hG0 i) (Finset.mem_univ i)
    linarith
  have hGs1 : 1 ≤ Gs := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hG0 i)
  set K : ℝ := ∑ i, CW i * C₃ i
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hCW i) (hC₃ i)
  have hKle : ∀ i, CW i * C₃ i ≤ K := fun i ↦
    Finset.single_le_sum (f := fun i ↦ CW i * C₃ i) (fun i _ ↦ mul_nonneg (hCW i) (hC₃ i))
      (Finset.mem_univ i)
  set w : Fin C.M → ℝ := fun i ↦ C.deg i * max 1 (C.P i).δ ^ C.deg i
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ by positivity
  set Z : ℝ := ∑ i, w i
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun i _ ↦ hw0 i
  have hZle : ∀ i, w i ≤ Z := fun i ↦
    Finset.single_le_sum (f := w) (fun i _ ↦ hw0 i) (Finset.mem_univ i)
  obtain ⟨Λ, hΛ⟩ := pow_unbounded_of_one_lt (2 * (Z * K + 1) * Gs) (one_lt_two (α := ℝ))
  refine ⟨(∑ i, C.deg i) * Λ ^ m, fun k hk hdim ↦ ?_⟩
  obtain ⟨s, hs0, hs⟩ := C.exists_ne_zero_jetMap_eq_zero (k := k) (m₀ := m₀) (T := Λ * k)
    (by rwa [mul_pow, ← mul_assoc])
  have hj : ∀ i (j : Fin (C.deg i)), jet (Λ * k) (C.coeffs s.val i j) = 0 := fun i j ↦
    congrArg Subtype.val (congrFun (congrFun hs i) j)
  -- the smallness of the factor
  have hfac : Z * K * Gs ^ k * (1 / 2) ^ (Λ * k) ≤ 1 / 2 := by
    have h1 : (2 * (Z * K + 1) * Gs) ^ k ≤ 2 ^ (Λ * k) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hΛ.le k
    have h2 : 2 * (Z * K + 1) * Gs ^ k ≤ (2 * (Z * K + 1) * Gs) ^ k := by
      rw [mul_pow (2 * (Z * K + 1))]
      refine mul_le_mul_of_nonneg_right (le_self_pow₀ ?_ (by omega)) (by positivity)
      nlinarith [mul_nonneg hZ0 hK0]
    rw [div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith [one_le_pow₀ (n := k) hGs1, h2.trans h1]
  have hbound : ∀ N : ℝ, 0 < N → Close C s.val N → ∀ i (j : ℕ),
      ∀ z ∈ closedBall (0 : Fin m → ℂ) (C.P i).R,
        ‖C.coeffs s.val i j z‖ ≤ K * Gs ^ k * N := by
    intro N hN hclose i j z hz
    obtain ⟨h, hh, hb⟩ := hpatch i k s.val s.property N hN hclose
    have hq : Weierstrass.Hol (C.P i).R (C.P i).δ (h ∘ (C.P i).coord) := fun y _ ζ _ ↦ by
      have han : AnalyticAt ℂ h ((C.P i).coord (y, ζ)) :=
        DifferentiableOn.analyticOnNhd_of_finiteDimensional hh.differentiableOn isOpen_univ _
          (mem_univ _)
      exact han.comp_of_eq
        (analyticAt_const.add ((C.P i).Λ.toContinuousLinearMap.analyticAt _)) rfl
    have hM : 0 ≤ C₃ i * G i ^ k * N :=
      mul_nonneg (mul_nonneg (hC₃ i) (pow_nonneg (hG0 i) _)) hN.le
    refine (hW i _ _ (C.hol_locFun s.property i) hq _ hM (fun y hy ζ hζ ↦
      hb (y, ζ) ⟨hy, sphere_subset_closedBall hζ⟩) j z hz).trans ?_
    have h1 : CW i * C₃ i * G i ^ k ≤ K * Gs ^ k :=
      mul_le_mul (hKle i) (pow_le_pow_left₀ (hG0 i) (hGle i) k) (pow_nonneg (hG0 i) _) hK0
    calc CW i * (C₃ i * G i ^ k * N) = CW i * C₃ i * G i ^ k * N := by ring
      _ ≤ K * Gs ^ k * N := mul_le_mul_of_nonneg_right h1 hN.le
  -- the initial bound
  have hsb : ∀ i, ∃ M : ℝ, ∀ x ∈ C.B i, ‖s.val (C.iL i, C.iA i) x‖ ≤ M := fun i ↦
    (C.isCompact_B i).exists_bound_of_continuousOn
      ((s.property.1 (C.iL i, C.iA i)).continuousOn.mono (C.B_subset i))
  choose M hM using hsb
  set N₀ : ℝ := 1 + ∑ i, |M i|
  have hN₀0 : 0 < N₀ := by positivity
  have h0 := coeffs_eq_zero C s.property hj (K := K * Gs ^ k) (Z := Z) (N₀ := N₀) hN₀0
    (mul_nonneg hK0 (pow_nonneg (zero_le_one.trans hGs1) _)) hZle
    (by rw [← mul_assoc, ← mul_assoc]; exact hfac) hbound fun i x hx ↦ by
      have := Finset.single_le_sum (f := fun i ↦ |M i|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i)
      exact (hM i x (C.D_subset_B i hx)).trans
        ((le_abs_self _).trans (this.trans (le_add_of_nonneg_left zero_le_one)))
  exact exists_section_of_coeffs_eq_zero hσ hσ0 C s.property (fun h ↦ hs0 (Subtype.ext h)) h0

end FM
