/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Big.Lower
public import FeketeManifolds.Geometry.Gluing
public import FeketeManifolds.Geometry.Curvature
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Existence of the data of the two-step correction

If `A` is positive and `L` is semipositive and positive at a point, the data of the two-step
correction exist for all large twists `m₀`. In particular the high powers of a positive bundle have
nonzero sections.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace (Cn n) X]
  [IsManifold 𝓘(ℂ, Cn n) ∞ X]
  [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] {V : Measure X}

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The volume of a compact manifold is finite. -/
theorem isFiniteMeasure_of_goodAtlas (𝒜 : GoodAtlas n X V) : IsFiniteMeasure V := by
  refine ⟨?_⟩
  have hcov : (univ : Set X) ⊆ ⋃ j, (𝒜.e j).symm '' ball (𝒜.c j) 𝒜.ρ := by
    intro x _
    obtain ⟨j, hx, hxb⟩ := 𝒜.cover x
    exact mem_iUnion.2 ⟨j, 𝒜.e j x, hxb, (𝒜.e j).left_inv hx⟩
  refine (measure_mono hcov).trans_lt ((measure_iUnion_fintype_le V _).trans_lt
    (ENNReal.sum_lt_top.2 fun j _ ↦ ?_))
  have h4 : ball (𝒜.c j) 𝒜.ρ ⊆ closedBall (𝒜.c j) (4 * 𝒜.ρ) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [𝒜.ρ_pos]))
  have htar : ball (𝒜.c j) 𝒜.ρ ⊆ (𝒜.e j).target := h4.trans (𝒜.closedBall_subset j)
  have heq := (𝒜.e j).symm_image_eq_source_inter_preimage htar
  have ho : IsOpen ((𝒜.e j).symm '' ball (𝒜.c j) 𝒜.ρ) :=
    heq ▸ (𝒜.e j).isOpen_inter_preimage isOpen_ball
  have himg : 𝒜.e j '' ((𝒜.e j).symm '' ball (𝒜.c j) 𝒜.ρ) = ball (𝒜.c j) 𝒜.ρ :=
    (𝒜.e j).toPartialEquiv.image_symm_image_of_subset_target htar
  rw [𝒜.volume_eq j _ (heq ▸ inter_subset_left) ho.measurableSet, himg]
  refine lt_of_le_of_lt (setLIntegral_mono measurable_const fun z hz ↦
    ENNReal.ofReal_le_ofReal (𝒜.w_mem j z (h4 hz)).2) ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

omit [CompactSpace X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] in
/-- At a point of positive curvature, the Levi form is bounded below on a ball of any chart. -/
theorem exists_le_levi_of_isPositiveAt {L : HermitianLineBundle n X} {x : X}
    (hx : L.IsPositiveAt x) {e : OpenPartialHomeomorph X (Cn n)} (he : e ∈ atlas (Cn n) X)
    (hxe : x ∈ e.source) {i : L.ι} (hi : x ∈ L.U i) :
    ∃ r b : ℝ, 0 < r ∧ 0 < b ∧ closedBall (e x) r ⊆ e.target ∧
      (∀ z ∈ closedBall (e x) r, ∀ v, b * ‖v‖ ^ 2 ≤ levi (L.φ i ∘ e.symm) z v) := by
  set u := L.φ i ∘ e.symm
  set O := e.target ∩ e.symm ⁻¹' L.U i
  have hOo : IsOpen O := e.isOpen_inter_preimage_symm (L.isOpen_U i)
  have huO : ContDiffOn ℝ ∞ u O := contDiffOn_weight L i he
  have hxO : e x ∈ O := ⟨e.map_source hxe, by rwa [mem_preimage, e.left_inv hxe]⟩
  have h2 : ContDiffOn ℝ 2 u O := huO.of_le (by exact WithTop.coe_le_coe.2 le_top)
  have h3 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) O :=
    (h2.fderiv_of_isOpen (m := 1) hOo le_rfl).continuousOn_fderiv_of_isOpen hOo le_rfl
  have hc : ∀ᶠ z in 𝓝 (e x), ∀ v ∈ sphere (0 : Cn n) 1, 0 < levi u z v := by
    refine (isCompact_sphere (0 : Cn n) 1).eventually_forall_of_forall_eventually fun v hv ↦ ?_
    have h4 : ContinuousAt (fun p : Cn n × Cn n ↦ fderiv ℝ (fderiv ℝ u) p.1) (e x, v) :=
      (h3.continuousAt (hOo.mem_nhds hxO)).comp_of_eq continuousAt_fst rfl
    have h5 : ∀ f : Cn n × Cn n → Cn n, Continuous f → ContinuousAt
        (fun p : Cn n × Cn n ↦ fderiv ℝ (fderiv ℝ u) p.1 (f p) (f p)) (e x, v) :=
      fun f hf ↦ (h4.clm_apply hf.continuousAt).clm_apply hf.continuousAt
    have h6 : ContinuousAt (fun p : Cn n × Cn n ↦ levi u p.1 p.2) (e x, v) :=
      ((h5 _ continuous_snd).add (h5 _ (continuous_snd.const_smul Complex.I))).div_const 4
    refine h6.eventually_const_lt (hx.levi_pos he hxe hi fun h0 ↦ ?_)
    have h1 : v = 0 := h0
    rw [h1, mem_sphere_zero_iff_norm, norm_zero] at hv
    exact zero_ne_one hv
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hc.and (hOo.mem_nhds hxO))
  have hKO : closedBall (e x) r ⊆ O := fun z hz ↦ (hsub hz).2
  obtain ⟨b, hb, hbl⟩ := exists_le_levi hOo huO (isCompact_closedBall (e x) r) hKO
    fun z hz v hv ↦ by
      have h1 := (hsub hz).1 (‖v‖⁻¹ • v) (by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)])
      have h7 : levi u z (‖v‖⁻¹ • v) = ‖v‖⁻¹ ^ 2 * levi u z v := by
        have : Complex.I • ‖v‖⁻¹ • v = ‖v‖⁻¹ • Complex.I • v := smul_comm _ _ _
        simp only [levi, hess, this, map_smul, smul_apply, smul_eq_mul]
        ring
      rw [h7] at h1
      exact pos_of_mul_pos_right h1 (sq_nonneg _)
  exact ⟨r, b, hr, hb, hKO.trans inter_subset_left, hbl⟩

omit [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
omit [CompactSpace X] in
/-- The data of the two-step correction at a prescribed chart, frame and point, for all large
twists. -/
theorem exists_spot_at {A L : HermitianLineBundle n X} (hA : A.IsPositive)
    (hL : L.IsSemipositive) (𝒜 : GoodAtlas n X V) (i : Fin 𝒜.N → L.ι × A.ι)
    (hi : ∀ j, (𝒜.e j).symm '' closedBall (𝒜.c j) (4 * 𝒜.ρ) ⊆ L.U (i j).1 ∩ A.U (i j).2)
    (j : Fin 𝒜.N) {x₀ : X} (hx : L.IsPositiveAt x₀) (hx0 : x₀ ∈ (𝒜.e j).source)
    (hxb : 𝒜.e j x₀ ∈ ball (𝒜.c j) 𝒜.ρ) :
    ∃ m₁ : ℕ, ∀ m₀ ≥ m₁, ∃ S : Spot L A V,
      S.e = 𝒜.e j ∧ S.i₀ = i j ∧ S.c = 𝒜.e j x₀ ∧ S.m₀ = m₀ := by
  obtain ⟨C, K₀, hC, hK₀, hglue⟩ := 𝒜.exists_section_near
  have h34 : ∀ j, closedBall (𝒜.c j) (4 * 𝒜.ρ) ⊆ (𝒜.e j).target := 𝒜.closedBall_subset
  -- the lower bound of the Levi form of `A`
  have hAj : ∀ j, ∃ a : ℝ, 0 < a ∧ ∀ z ∈ closedBall (𝒜.c j) (4 * 𝒜.ρ), ∀ v,
      a * ‖v‖ ^ 2 ≤ levi (A.φ (i j).2 ∘ (𝒜.e j).symm) z v := by
    intro j
    have hsubO : closedBall (𝒜.c j) (4 * 𝒜.ρ) ⊆
        (𝒜.e j).target ∩ (𝒜.e j).symm ⁻¹' A.U (i j).2 := fun z hz ↦
      ⟨h34 j hz, (hi j ⟨z, hz, rfl⟩).2⟩
    refine exists_le_levi ((𝒜.e j).isOpen_inter_preimage_symm (A.isOpen_U _))
      (contDiffOn_weight A _ (𝒜.mem_atlas j)) (isCompact_closedBall _ _) hsubO fun z hz v hv ↦ ?_
    have h := (hA ((𝒜.e j).symm z)).levi_pos (𝒜.mem_atlas j)
      ((𝒜.e j).map_target (h34 j hz)) (hsubO hz).2 hv
    rwa [(𝒜.e j).right_inv (h34 j hz)] at h
  choose a ha hal using hAj
  have hne : (Finset.univ : Finset (Fin 𝒜.N)).Nonempty := ⟨j, Finset.mem_univ _⟩
  set a₀ := Finset.univ.inf' hne a
  have ha₀0 : 0 < a₀ := (Finset.lt_inf'_iff hne).2 fun j _ ↦ ha j
  -- the spot
  have hx04 : 𝒜.e j x₀ ∈ closedBall (𝒜.c j) (4 * 𝒜.ρ) :=
    closedBall_subset_closedBall (by linarith [𝒜.ρ_pos]) (ball_subset_closedBall hxb)
  have hx0U : x₀ ∈ L.U (i j).1 := by
    have h := (hi j ⟨_, hx04, rfl⟩).1
    rwa [(𝒜.e j).left_inv hx0] at h
  obtain ⟨r, b, hr, hb, -, hbl⟩ :=
    exists_le_levi_of_isPositiveAt hx (𝒜.mem_atlas j) hx0 hx0U
  set r' : ℝ := min r (3 * 𝒜.ρ) / 4 with hr'
  have hr'0 : 0 < r' := by
    have := lt_min hr (show (0 : ℝ) < 3 * 𝒜.ρ by linarith [𝒜.ρ_pos])
    positivity
  have h4r : 4 * r' = min r (3 * 𝒜.ρ) := by
    rw [hr']
    ring
  have hball : closedBall (𝒜.e j x₀) (4 * r') ⊆ closedBall (𝒜.c j) (4 * 𝒜.ρ) := fun z hz ↦ by
    rw [h4r, mem_closedBall] at hz
    rw [mem_closedBall]
    have h1 := hz.trans (min_le_right _ _)
    have h2 := (mem_ball.1 hxb).le
    linarith [dist_triangle z (𝒜.e j x₀) (𝒜.c j)]
  obtain ⟨m₁, hm₁⟩ := exists_nat_ge (max K₀ 1 / a₀)
  refine ⟨m₁, fun m₀ hm₀ ↦ ?_⟩
  have hm : max K₀ 1 ≤ m₀ * a₀ := by
    rw [← div_le_iff₀ ha₀0]
    exact hm₁.trans (by exact_mod_cast hm₀)
  have hK : K₀ ≤ m₀ * a₀ := (le_max_left _ _).trans hm
  have hK0 : (0 : ℝ) < m₀ * a₀ := hK₀.trans_le hK
  refine ⟨{
    𝒜 := 𝒜
    i := i
    sub := hi
    j := j
    c := 𝒜.e j x₀
    r := r'
    r_pos := hr'0
    ball_sub := hball
    b := b
    b_pos := hb
    le_levi := fun z hz v ↦ hbl z
      (closedBall_subset_closedBall (h4r.le.trans (min_le_left _ _)) hz) v
    m₀ := m₀
    Cg := C / (m₀ * a₀)
    Cg_pos := div_pos hC hK0
    K := m₀ * a₀
    K_pos := hK0
    le_levi_A := fun j z hz v ↦ by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (hal j z hz v)) (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ _)) (sq_nonneg _)
    levi_nonneg := fun j z hz v ↦ by
      have h := hL.levi_nonneg (𝒜.mem_atlas j) ((𝒜.e j).map_target (h34 j hz))
        (hi j ⟨z, hz, rfl⟩).1 v
      rwa [(𝒜.e j).right_inv (h34 j hz)] at h
    glue := fun E i' h1 h2 g hg ↦ hglue E i' h1 _ hK h2 g hg }, rfl, rfl, rfl, rfl⟩

/-- The data of the two-step correction exist for all large twists. -/
theorem exists_spot (hV : IsVolume n V) {A L : HermitianLineBundle n X} (hA : A.IsPositive)
    (hL : L.IsSemipositive) {x₀ : X} (hx : L.IsPositiveAt x₀) :
    ∃ m₁ : ℕ, ∀ m₀ ≥ m₁, ∃ S : Spot L A V, S.m₀ = m₀ := by
  obtain ⟨𝒜, i, hi⟩ := exists_goodAtlas (n := n) hV
    (U := fun p : L.ι × A.ι ↦ L.U p.1 ∩ A.U p.2) (fun p ↦ (L.isOpen_U _).inter (A.isOpen_U _))
    fun x ↦ by
      obtain ⟨a, ha⟩ := L.exists_mem_U x
      obtain ⟨b, hb⟩ := A.exists_mem_U x
      exact ⟨(a, b), ha, hb⟩
  obtain ⟨j, hx0, hxb⟩ := 𝒜.cover x₀
  obtain ⟨m₁, h⟩ := exists_spot_at hA hL 𝒜 i hi j hx hx0 hxb
  exact ⟨m₁, fun m₀ hm₀ ↦ (h m₀ hm₀).imp fun _ hS ↦ hS.2.2.2⟩

omit [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X] in
/-- A nonzero section of `Aᵏ ⊗ Aᵐ` gives a nonzero section of `Aᵏ⁺ᵐ`. -/
theorem exists_section_pow_add (A : HermitianLineBundle n X) (k m : ℕ)
    (h : ∃ s ∈ ((A.pow k).tensor (A.pow m)).sections, s ≠ 0) :
    ∃ σ ∈ (A.pow (k + m)).sections, σ ≠ 0 := by
  obtain ⟨s, hs, hs0⟩ := h
  refine ⟨fun i ↦ s (i, i), ⟨fun i ↦ ?_, fun i j x hx ↦ ?_, fun i x hx ↦ ?_⟩, fun h0 ↦ hs0 ?_⟩
  · exact (hs.1 (i, i)).mono fun x hx ↦ ⟨hx, hx⟩
  · change s (i, i) x = A.g i j x ^ (k + m) * s (j, j) x
    rw [pow_add]
    exact hs.2.1 (i, i) (j, j) x ⟨⟨hx.1, hx.1⟩, hx.2, hx.2⟩
  · exact hs.2.2 (i, i) x fun h ↦ hx h.1
  · funext p x
    by_cases hx : x ∈ ((A.pow k).tensor (A.pow m)).U p
    · have h1 := hs.2.1 p (p.1, p.1) x ⟨hx, hx.1, hx.1⟩
      have h2 : s (p.1, p.1) x = 0 := congrFun (congrFun h0 p.1) x
      rw [h1, h2, mul_zero]
      rfl
    · exact hs.2.2 p x hx

/-- The high powers of a positive bundle have nonzero sections. -/
theorem exists_section_pow_of_isPositive [Nonempty X] (hn : 1 ≤ n) (hV : IsVolume n V)
    {A : HermitianLineBundle n X} (hA : A.IsPositive) :
    ∀ᶠ k : ℕ in atTop, ∃ σ ∈ (A.pow k).sections, σ ≠ 0 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hsemi : A.IsSemipositive := fun i x hx v ↦ by
    rcases eq_or_ne v 0 with rfl | hv
    · exact le_of_eq (by simp [HermitianLineBundle.curvature, levi, hess])
    · exact (hA x i hx v hv).le
  obtain ⟨m₁, hm₁⟩ := exists_spot hV hA hsemi (hA x₀)
  obtain ⟨S, -⟩ := hm₁ m₁ le_rfl
  have := isFiniteMeasure_of_goodAtlas S.𝒜
  obtain ⟨c, hc, hev⟩ := S.exists_le_finrank hn
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 1))
  refine eventually_atTop.2 ⟨k₀ + S.m₀, fun N hN ↦ ?_⟩
  obtain ⟨hk, hk1⟩ := hk₀ (N - S.m₀) (by omega)
  have h1 := exists_section_pow_add A (N - S.m₀) S.m₀ (by
    have hpos : 0 < finrank ℂ (S.E (N - S.m₀)).sections := by
      have : (0 : ℝ) < c * ((N - S.m₀ : ℕ) : ℝ) ^ n :=
        mul_pos hc (pow_pos (by exact_mod_cast hk1) _)
      exact_mod_cast this.trans_le hk
    have := finiteDimensional_sections_of (S.E (N - S.m₀))
    obtain ⟨s, hs⟩ := finrank_pos_iff_exists_ne_zero.1 hpos
    exact ⟨s.val, s.property, fun h ↦ hs (Subtype.ext h)⟩)
  rwa [Nat.sub_add_cancel (by omega)] at h1

end FM
