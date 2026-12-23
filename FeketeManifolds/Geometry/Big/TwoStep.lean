/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Big.Correction
public import FeketeManifolds.Geometry.Sections
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# The two-step correction

A smooth section of `Lᵏ ⊗ Aᵐ⁰` supported in a small chart ball, where `L` is positive, is close to
a holomorphic section: the squared distance is at most `C / k` times its `∂̄`-energy.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle TauCeti
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Cn n) X]

/-- The pointwise norm of a compatible family in any frame. -/
theorem norm_sq_val_eq (E : HermitianLineBundle n X) {f : E.ι → X → ℂ}
    (hf : ∀ i j, ∀ x ∈ E.U i ∩ E.U j, f i x = E.g i j x * f j x) {i : E.ι} {x : X}
    (hx : x ∈ E.U i) : ‖E.val f x‖ ^ 2 = ‖f i x‖ ^ 2 * Real.exp (-E.φ i x) := by
  rw [E.norm_val_of_trans hf hx, mul_pow, ← Real.exp_natCast_mul]
  congr 2
  push_cast
  ring

/-- The pointwise norm of a compatible continuous family is continuous. -/
theorem continuous_norm_sq_val (E : HermitianLineBundle n X) {f : E.ι → X → ℂ}
    (hc : ∀ i, ContinuousOn (f i) (E.U i))
    (hf : ∀ i j, ∀ x ∈ E.U i ∩ E.U j, f i x = E.g i j x * f j x) :
    Continuous fun x ↦ ‖E.val f x‖ ^ 2 := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  obtain ⟨i, hi⟩ := E.exists_mem_U x
  have hn := (E.isOpen_U i).mem_nhds hi
  have h : ContinuousAt (fun y ↦ ‖f i y‖ ^ 2 * Real.exp (-E.φ i y)) x :=
    (((hc i).continuousAt hn).norm.pow 2).mul
      (((E.contMDiffOn_φ i).continuousOn.continuousAt hn).neg.rexp)
  refine h.congr ?_
  filter_upwards [hn] with y hy
  exact (norm_sq_val_eq E hf hy).symm

/-- The values of a difference of families. -/
theorem val_sub (E : HermitianLineBundle n X) (f g : E.ι → X → ℂ) (x : X) :
    E.val (f - g) x = E.val f x - E.val g x := by
  simp only [HermitianLineBundle.val, Pi.sub_apply, sub_mul]

variable [MeasurableSpace X] {V : Measure X}

/-- `‖a - c‖² ≤ 2 ‖a - b‖² + 2 ‖b - c‖²`, integrated. -/
theorem integral_norm_sq_val_sub_le [CompactSpace X] [BorelSpace X] [IsFiniteMeasure V]
    (E : HermitianLineBundle n X) {a b c : E.ι → X → ℂ}
    (hab : Continuous fun x ↦ ‖E.val (a - b) x‖ ^ 2)
    (hbc : Continuous fun x ↦ ‖E.val (b - c) x‖ ^ 2)
    (hac : Continuous fun x ↦ ‖E.val (a - c) x‖ ^ 2) :
    ∫ x, ‖E.val (a - c) x‖ ^ 2 ∂V ≤
      2 * ∫ x, ‖E.val (a - b) x‖ ^ 2 ∂V + 2 * ∫ x, ‖E.val (b - c) x‖ ^ 2 ∂V := by
  have hi : ∀ h : X → ℝ, Continuous h → Integrable h V := fun h hh ↦
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi _ hab).const_mul 2) ((hi _ hbc).const_mul 2)]
  refine integral_mono (hi _ hac) (((hi _ hab).const_mul 2).add ((hi _ hbc).const_mul 2))
    fun x ↦ ?_
  change _ ≤ 2 * _ + 2 * _
  have h : E.val (a - c) x = E.val (a - b) x + E.val (b - c) x := by
    simp only [val_sub]
    ring
  rw [h]
  have h1 := norm_add_le (E.val (a - b) x) (E.val (b - c) x)
  nlinarith [norm_nonneg (E.val (a - b) x + E.val (b - c) x),
    sq_nonneg (‖E.val (a - b) x‖ - ‖E.val (b - c) x‖)]

/-- A cutoff function on a ball: its `∂̄` is bounded and vanishes where it equals `1`. -/
theorem exists_cutoff (c : Cn n) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ θ : Cn n → ℝ, ContDiff ℝ ∞ θ ∧ (∀ z, 0 ≤ θ z ∧ θ z ≤ 1) ∧
      (∀ z ∈ closedBall c ρ, θ z = 1) ∧ tsupport θ ⊆ closedBall c (3 / 2 * ρ) ∧
      ∃ M : ℝ, 0 ≤ M ∧ (∀ z, ‖conjWirtingerDeriv (fun w ↦ (θ w : ℂ)) z‖ ≤ M) ∧
        ∀ z ∈ closedBall c ρ, conjWirtingerDeriv (fun w ↦ (θ w : ℂ)) z = 0 := by
  let b : ContDiffBump c := ⟨ρ, 3 / 2 * ρ, hρ, by linarith⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  have hbc : ContDiff ℝ ∞ fun w ↦ (b w : ℂ) := Complex.ofRealCLM.contDiff.comp hb
  have hbs : HasCompactSupport fun w ↦ (b w : ℂ) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hc : Continuous (conjWirtingerDeriv fun w ↦ (b w : ℂ)) := by
    have h2 : ContDiff ℝ 2 fun w ↦ (b w : ℂ) := hbc.of_le (by exact WithTop.coe_le_coe.2 le_top)
    exact (h2.of_le one_le_two).continuous_conjWirtingerDeriv
  have hsupp : HasCompactSupport (conjWirtingerDeriv fun w ↦ (b w : ℂ)) := by
    refine HasCompactSupport.intro' hbs (isClosed_tsupport _) fun z hz ↦ ?_
    exact conjWirtingerDeriv_of_notMem_tsupport hz
  obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support hsupp
  refine ⟨b, hb, fun z ↦ ⟨b.nonneg, b.le_one⟩, fun z hz ↦ b.one_of_mem_closedBall hz,
    b.tsupport_eq.subset, M, (norm_nonneg _).trans (hM c), hM, fun z hz ↦ ?_⟩
  have h1 : b z = 1 := b.one_of_mem_closedBall hz
  have hmax : IsLocalMax b z := Eventually.of_forall fun w ↦ h1 ▸ b.le_one
  have h0 : fderiv ℝ (fun w ↦ (b w : ℂ)) z = 0 := by
    have hd : DifferentiableAt ℝ b z := hb.contDiffAt.differentiableAt (by simp)
    have h2 := Complex.ofRealCLM.hasFDerivAt.comp z hd.hasFDerivAt
    rw [hmax.fderiv_eq_zero, ContinuousLinearMap.comp_zero] at h2
    exact h2.fderiv
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [conjWirtingerDeriv_apply, h0]

/-- The data of the two-step correction: a frame and a ball in a chart of a good atlas, on which
the weight of `L` is strictly plurisubharmonic. -/
structure Spot (L A : HermitianLineBundle n X) (V : Measure X) where
  /-- The good atlas. -/
  𝒜 : GoodAtlas n X V
  /-- The frames of the charts. -/
  i : Fin 𝒜.N → L.ι × A.ι
  sub : ∀ j, (𝒜.e j).symm '' closedBall (𝒜.c j) (4 * 𝒜.ρ) ⊆ L.U (i j).1 ∩ A.U (i j).2
  /-- The chart of the spot. -/
  j : Fin 𝒜.N
  /-- The centre of the ball. -/
  c : Cn n
  /-- The radius of the ball. -/
  r : ℝ
  r_pos : 0 < r
  ball_sub : closedBall c (4 * r) ⊆ closedBall (𝒜.c j) (4 * 𝒜.ρ)
  /-- The lower bound of the Levi form of `L` on the ball. -/
  b : ℝ
  b_pos : 0 < b
  le_levi : ∀ z ∈ closedBall c (4 * r), ∀ v, b * ‖v‖ ^ 2 ≤ levi (L.φ (i j).1 ∘ (𝒜.e j).symm) z v
  /-- The twist. -/
  m₀ : ℕ
  /-- The constant of the gluing theorem. -/
  Cg : ℝ
  Cg_pos : 0 < Cg
  /-- The lower bound of the Levi form of `A^m₀`. -/
  K : ℝ
  K_pos : 0 < K
  le_levi_A : ∀ j, ∀ z ∈ closedBall (𝒜.c j) (4 * 𝒜.ρ), ∀ v,
    K * ‖v‖ ^ 2 ≤ m₀ * levi (A.φ (i j).2 ∘ (𝒜.e j).symm) z v
  levi_nonneg : ∀ j, ∀ z ∈ closedBall (𝒜.c j) (4 * 𝒜.ρ), ∀ v,
    0 ≤ levi (L.φ (i j).1 ∘ (𝒜.e j).symm) z v
  glue : ∀ (E : HermitianLineBundle n X) (i' : Fin 𝒜.N → E.ι),
    (∀ j, (𝒜.e j).symm '' closedBall (𝒜.c j) (4 * 𝒜.ρ) ⊆ E.U (i' j)) →
    (∀ j, ∀ z ∈ closedBall (𝒜.c j) (4 * 𝒜.ρ), ∀ v,
      K * ‖v‖ ^ 2 ≤ levi (E.φ (i' j) ∘ (𝒜.e j).symm) z v) →
    ∀ g : E.ι → X → ℂ, E.IsSmoothSection g → ∃ s ∈ E.sections,
      ∫ x, ‖E.val (g - s) x‖ ^ 2 ∂V ≤ Cg * 𝒜.energy E i' g

namespace Spot

variable {L A : HermitianLineBundle n X} (S : Spot L A V)

/-- The bundle `Lᵏ ⊗ Aᵐ⁰`. -/
def E (_S : Spot L A V) (k : ℕ) : HermitianLineBundle n X := (L.pow k).tensor (A.pow _S.m₀)

/-- The chart of the spot. -/
def e : OpenPartialHomeomorph X (Cn n) := S.𝒜.e S.j

/-- The frame of the spot. -/
def i₀ : L.ι × A.ι := S.i S.j

/-- The weight of `Lᵏ ⊗ Aᵐ⁰` in the chart of the spot. -/
def Ψ (k : ℕ) : Cn n → ℝ := (S.E k).φ S.i₀ ∘ S.e.symm

/-- The domain of the weight. -/
def W : Set (Cn n) := S.e.target ∩ S.e.symm ⁻¹' (L.U S.i₀.1 ∩ A.U S.i₀.2)

/-- The domain of the weight in the chart is open. -/
theorem isOpen_W : IsOpen S.W :=
  S.e.isOpen_inter_preimage_symm ((L.isOpen_U _).inter (A.isOpen_U _))

/-- The ball of the spot lies in the domain of the weight. -/
theorem ball_sub_W : closedBall S.c (4 * S.r) ⊆ S.W := fun _ hz ↦
  ⟨S.𝒜.closedBall_subset S.j (S.ball_sub hz), S.sub S.j ⟨_, S.ball_sub hz, rfl⟩⟩

/-- The weight of the spot is smooth. -/
theorem contDiffOn_Ψ [IsManifold 𝓘(ℝ, Cn n) ∞ X] (k : ℕ) : ContDiffOn ℝ ∞ (S.Ψ k) S.W :=
  contDiffOn_weight (S.E k) S.i₀ (S.𝒜.mem_atlas S.j)

/-- The Levi form of the weight of `Lᵏ ⊗ Aᵐ⁰`. -/
theorem levi_E [IsManifold 𝓘(ℝ, Cn n) ∞ X] (k : ℕ) (j : Fin S.𝒜.N) {z : Cn n}
    (hz : z ∈ closedBall (S.𝒜.c j) (4 * S.𝒜.ρ)) (v : Cn n) :
    levi ((S.E k).φ (S.i j) ∘ (S.𝒜.e j).symm) z v =
      k * levi (L.φ (S.i j).1 ∘ (S.𝒜.e j).symm) z v +
        S.m₀ * levi (A.φ (S.i j).2 ∘ (S.𝒜.e j).symm) z v := by
  have h := S.sub j ⟨z, hz, rfl⟩
  exact levi_weight L A k S.m₀ (S.i j) (S.𝒜.mem_atlas j) (S.𝒜.closedBall_subset j hz) h.1 h.2 v

/-- The weight of `Lᵏ ⊗ Aᵐ⁰` is positive with a constant independent of `k`. -/
theorem le_levi_E [IsManifold 𝓘(ℝ, Cn n) ∞ X] (k : ℕ) (j : Fin S.𝒜.N) {z : Cn n}
    (hz : z ∈ closedBall (S.𝒜.c j) (4 * S.𝒜.ρ)) (v : Cn n) :
    S.K * ‖v‖ ^ 2 ≤ levi ((S.E k).φ (S.i j) ∘ (S.𝒜.e j).symm) z v := by
  rw [S.levi_E k j hz]
  exact (S.le_levi_A j z hz v).trans
    (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (S.levi_nonneg j z hz v)))

/-- On the ball of the spot the Levi form of the weight grows like `k`. -/
theorem le_levi_Ψ [IsManifold 𝓘(ℝ, Cn n) ∞ X] (k : ℕ) {z : Cn n}
    (hz : z ∈ closedBall S.c (4 * S.r)) (v : Cn n) :
    k * S.b * ‖v‖ ^ 2 ≤ levi (S.Ψ k) z v := by
  change _ ≤ levi ((S.E k).φ (S.i S.j) ∘ (S.𝒜.e S.j).symm) z v
  rw [S.levi_E k S.j (S.ball_sub hz), mul_assoc]
  refine (mul_le_mul_of_nonneg_left (S.le_levi z hz v) (Nat.cast_nonneg _)).trans
    (le_add_of_nonneg_right ?_)
  exact (mul_nonneg S.K_pos.le (sq_nonneg _)).trans (S.le_levi_A S.j z (S.ball_sub hz) v)

/-- The frame of the spot contains the compact sets of the ball. -/
theorem fitting (k : ℕ) {t : ℝ} (ht : t ≤ 4 * S.r) :
    Fitting (S.E k) S.i₀ S.e (closedBall S.c t) where
  isCompact := isCompact_closedBall _ _
  subset := (closedBall_subset_closedBall ht).trans (S.ball_sub_W.trans inter_subset_left)
  mem_U _ hz := (S.ball_sub_W (closedBall_subset_closedBall ht hz)).2

/-- The `L²` distance of the extension of `G` to the extension of `θ h`. -/
private theorem integral_cut_le [CompactSpace X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] [BorelSpace X]
    [IsFiniteMeasure V] (k : ℕ) {G h : Cn n → ℂ} {θ : Cn n → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθ01 : ∀ z, 0 ≤ θ z ∧ θ z ≤ 1) (hθs : tsupport θ ⊆ closedBall S.c (3 / 2 * S.r))
    (hθ1 : ∀ z ∈ closedBall S.c S.r, θ z = 1) (hG : ContDiff ℝ ∞ G)
    (hGs : tsupport G ⊆ closedBall S.c S.r) (hh : ContDiff ℝ ∞ h) :
    Continuous (fun x ↦ ‖(S.E k).val (extSection (S.E k) S.i₀ S.e G -
        extSection (S.E k) S.i₀ S.e fun z ↦ θ z * h z) x‖ ^ 2) ∧
      ∫ x, ‖(S.E k).val (extSection (S.E k) S.i₀ S.e G -
          extSection (S.E k) S.i₀ S.e fun z ↦ θ z * h z) x‖ ^ 2 ∂V ≤
        S.𝒜.A * ∫ z in ball S.c (2 * S.r), ‖G z - h z‖ ^ 2 * Real.exp (-S.Ψ k z) := by
  classical
  set u : Cn n → ℂ := fun z ↦ θ z * (G z - h z) with hu
  have hr := S.r_pos
  have heq : extSection (S.E k) S.i₀ S.e G - extSection (S.E k) S.i₀ S.e (fun z ↦ θ z * h z) =
      extSection (S.E k) S.i₀ S.e u := by
    have hG1 : ∀ z, (θ z : ℂ) * G z = G z := fun z ↦ by
      by_cases hz : z ∈ tsupport G
      · rw [hθ1 z (hGs hz), Complex.ofReal_one, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
    funext i x
    simp only [Pi.sub_apply, extSection, hu]
    split_ifs
    · rw [mul_sub (θ (S.e x) : ℂ), hG1, mul_sub]
    · rw [sub_zero]
  rw [heq]
  have huc : ContDiff ℝ ∞ u := (Complex.ofRealCLM.contDiff.comp hθ).mul (hG.sub hh)
  have hus : tsupport u ⊆ closedBall S.c (3 / 2 * S.r) := by
    refine (closure_mono (fun z hz ↦ ?_)).trans hθs
    intro h0
    exact hz (by simp [hu, h0])
  have hfit := S.fitting k (t := 3 / 2 * S.r) (by linarith)
  have hval : ∀ x, ‖(S.E k).val (extSection (S.E k) S.i₀ S.e u) x‖ ^ 2 =
      if x ∈ S.e.source then ‖u (S.e x)‖ ^ 2 * Real.exp (-(S.E k).φ S.i₀ x) else 0 :=
    fun x ↦ norm_sq_val_extSection hfit hus x
  have hc : Continuous fun x ↦ ‖(S.E k).val (extSection (S.E k) S.i₀ S.e u) x‖ ^ 2 := by
    simp only [hval]
    refine continuous_extWeight hfit (f := fun z ↦ ‖u z‖ ^ 2) (huc.continuous.norm.pow 2) ?_
    refine (closure_mono (fun z hz ↦ ?_)).trans hus
    intro h0
    exact hz (by simp [h0])
  refine ⟨hc, ?_⟩
  have h2 : ball S.c (2 * S.r) ⊆ closedBall (S.𝒜.c S.j) (4 * S.𝒜.ρ) :=
    ((ball_subset_ball (by linarith)).trans ball_subset_closedBall).trans S.ball_sub
  have htar : ball S.c (2 * S.r) ⊆ S.e.target := h2.trans (S.𝒜.closedBall_subset S.j)
  have h32 : closedBall S.c (3 / 2 * S.r) ⊆ ball S.c (2 * S.r) :=
    closedBall_subset_ball (by linarith)
  have h1 : ∫ x, ‖(S.E k).val (extSection (S.E k) S.i₀ S.e u) x‖ ^ 2 ∂V ≤
      S.𝒜.A * ∫ z in ball S.c (2 * S.r), ‖u z‖ ^ 2 * Real.exp (-S.Ψ k z) := by
    refine integral_le_of_chart S.𝒜 S.j h2 hc (fun _ ↦ sq_nonneg _) (fun x hx ↦ ?_)
      fun z hz ↦ ?_
    · rw [hval]
      split_ifs with hxs
      swap
      · rfl
      have : u (S.e x) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
        hx ⟨S.e x, h32 (hus hm), S.e.left_inv hxs⟩
      rw [this, norm_zero, zero_pow two_ne_zero, zero_mul]
    · change ‖(S.E k).val (extSection (S.E k) S.i₀ S.e u) (S.e.symm z)‖ ^ 2 = _
      rw [hval, ite_eq_left (S.e.map_target (htar hz)), S.e.right_inv (htar hz)]
      rfl
  have hΨ : ContinuousOn (S.Ψ k) (closedBall S.c (4 * S.r)) :=
    (S.contDiffOn_Ψ k).continuousOn.mono S.ball_sub_W
  have hint : ∀ v : Cn n → ℂ, Continuous v →
      IntegrableOn (fun z ↦ ‖v z‖ ^ 2 * Real.exp (-S.Ψ k z)) (ball S.c (2 * S.r)) := by
    intro v hv
    refine (ContinuousOn.integrableOn_compact (isCompact_closedBall S.c (2 * S.r)) ?_).mono_set
      ball_subset_closedBall
    exact (hv.norm.pow 2).continuousOn.mul
      (hΨ.mono (closedBall_subset_closedBall (by linarith))).neg.rexp
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans S.𝒜.one_le_A))
  refine setIntegral_mono_on (hint u huc.continuous) (hint _ (hG.continuous.sub hh.continuous))
    measurableSet_ball fun z _ ↦ mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [hu, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hθ01 z).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hθ01 z).2

/-- The energy of the extension of the cut-off of a holomorphic function `h`. -/
private theorem energy_cut_le [CompactSpace X] [IsManifold 𝓘(ℝ, Cn n) ∞ X] (k : ℕ) {Ce M : ℝ}
    (hCe0 : 0 ≤ Ce)
    (hCe : ∀ (E : HermitianLineBundle n X) (i : Fin S.𝒜.N → E.ι) (i₀ : E.ι),
      (∀ j, (S.𝒜.e j).symm '' closedBall (S.𝒜.c j) (4 * S.𝒜.ρ) ⊆ E.U (i j)) →
      Fitting E i₀ (S.𝒜.e S.j) (closedBall S.c (3 / 2 * S.r)) → ∀ u : Cn n → ℂ,
        ContDiff ℝ ∞ u → tsupport u ⊆ closedBall S.c (3 / 2 * S.r) →
          S.𝒜.energy E i (extSection E i₀ (S.𝒜.e S.j) u) ≤
            Ce * ∫ z in ball S.c (2 * S.r), ‖conjWirtingerDeriv u z‖ ^ 2 *
              Real.exp (-E.φ i₀ ((S.𝒜.e S.j).symm z)))
    (hfit : Fitting (S.E k) S.i₀ S.e (closedBall S.c (3 / 2 * S.r))) {θ : Cn n → ℝ}
    {G h : Cn n → ℂ} (huc : ContDiff ℝ ∞ fun z ↦ (θ z : ℂ) * h z)
    (hus : tsupport (fun z ↦ (θ z : ℂ) * h z) ⊆ closedBall S.c (3 / 2 * S.r))
    (hθ : ContDiff ℝ ∞ θ)
    (hMz : ∀ z ∈ closedBall S.c S.r, conjWirtingerDeriv (fun w ↦ (θ w : ℂ)) z = 0)
    (hM : ∀ z, ‖conjWirtingerDeriv (fun w ↦ (θ w : ℂ)) z‖ ≤ M) (hG : ContDiff ℝ ∞ G)
    (hGs : tsupport G ⊆ closedBall S.c S.r) (hh : Differentiable ℂ h) :
    S.𝒜.energy (S.E k) S.i (extSection (S.E k) S.i₀ S.e fun z ↦ (θ z : ℂ) * h z) ≤
      Ce * (M ^ 2 * ∫ z in ball S.c (2 * S.r), ‖G z - h z‖ ^ 2 * Real.exp (-S.Ψ k z)) := by
  have hr := S.r_pos
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM S.c)
  refine (hCe (S.E k) S.i S.i₀ S.sub hfit _ huc hus).trans (mul_le_mul_of_nonneg_left ?_ hCe0)
  have hΨ : ContinuousOn (S.Ψ k) (closedBall S.c (4 * S.r)) :=
    (S.contDiffOn_Ψ k).continuousOn.mono S.ball_sub_W
  have hpt : ∀ z, ‖conjWirtingerDeriv (fun w ↦ (θ w : ℂ) * h w) z‖ ≤ M * ‖G z - h z‖ := by
    intro z
    have hθc : DifferentiableAt ℝ (fun w ↦ (θ w : ℂ)) z :=
      (Complex.ofRealCLM.contDiff.comp hθ).contDiffAt.differentiableAt (by simp)
    have heq : (fun w ↦ (θ w : ℂ) * h w) = fun w ↦ h w • (θ w : ℂ) := by
      funext w
      rw [smul_eq_mul, mul_comm]
    have hle : ‖conjWirtingerDeriv (fun w ↦ (θ w : ℂ) * h w) z‖ ≤
        ‖h z‖ * ‖conjWirtingerDeriv (fun w ↦ (θ w : ℂ)) z‖ := by
      rw [heq]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      rw [conjWirtingerDeriv_smul_apply ((hh z).restrictScalars ℝ) hθc,
        (hh z).conjWirtingerDeriv_eq_zero, zero_apply, zero_smul, add_zero, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    by_cases hz : z ∈ closedBall S.c S.r
    · rw [hMz z hz, norm_zero, mul_zero] at hle
      exact hle.trans (mul_nonneg hM0 (norm_nonneg _))
    · have h0 : G z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (hGs h)
      rw [h0, zero_sub, norm_neg, mul_comm]
      exact hle.trans (mul_le_mul_of_nonneg_left (hM z) (norm_nonneg _))
  have hi : IntegrableOn (fun z ↦ ‖G z - h z‖ ^ 2 * Real.exp (-S.Ψ k z))
      (ball S.c (2 * S.r)) := by
    refine (ContinuousOn.integrableOn_compact (isCompact_closedBall S.c (2 * S.r)) ?_).mono_set
      ball_subset_closedBall
    exact ((hG.continuous.sub hh.continuous).norm.pow 2).continuousOn.mul
      (hΨ.mono (closedBall_subset_closedBall (by linarith))).neg.rexp
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun z ↦ by positivity)
    (hi.const_mul _) (Eventually.of_forall fun z ↦ ?_)
  change _ ≤ M ^ 2 * (‖G z - h z‖ ^ 2 * Real.exp (-S.Ψ k z))
  rw [← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hpt z) 2)
    (Real.exp_nonneg _)

/-- **The two-step correction.** -/
theorem exists_two_step [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X]
    [IsManifold 𝓘(ℝ, Cn n) ∞ X] [BorelSpace X] [IsFiniteMeasure V] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∀ G : Cn n → ℂ, ContDiff ℝ ∞ G →
      tsupport G ⊆ closedBall S.c S.r → ∀ ε : ℝ, 0 < ε → ∃ s ∈ (S.E k).sections,
        ∫ x, ‖(S.E k).val (extSection (S.E k) S.i₀ S.e G - s) x‖ ^ 2 ∂V ≤
          C / k * ((∫ z in ball S.c (3 * S.r),
            ‖conjWirtingerDeriv G z‖ ^ 2 * Real.exp (-S.Ψ k z)) + ε) := by
  classical
  have hr := S.r_pos
  have hA : 0 < S.𝒜.A := zero_lt_one.trans_le S.𝒜.one_le_A
  obtain ⟨θ, hθ, hθ01, hθ1, hθs, M, -, hM, hMz⟩ := exists_cutoff S.c hr
  have h2 : ball S.c (2 * S.r) ⊆ closedBall (S.𝒜.c S.j) (4 * S.𝒜.ρ) :=
    ((ball_subset_ball (by linarith)).trans ball_subset_closedBall).trans S.ball_sub
  have h32 : closedBall S.c (3 / 2 * S.r) ⊆ ball S.c (2 * S.r) :=
    closedBall_subset_ball (by linarith)
  obtain ⟨Ce, hCe0, hCe⟩ := exists_energy_le (V := V) S.𝒜 S.j h2
    (isCompact_closedBall S.c (3 / 2 * S.r)) h32
  set C₁ : ℝ := 2 * S.𝒜.A + 2 * (S.Cg * Ce * M ^ 2) with hC₁
  have hC₁0 : 0 ≤ C₁ := by
    have := S.Cg_pos
    positivity
  refine ⟨C₁ / S.b, div_nonneg hC₁0 S.b_pos.le, fun k hk G hG hGs ε hε ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set vol : ℝ := volume.real (ball S.c (3 * S.r)) with hvol
  have hvol0 : 0 < vol := ENNReal.toReal_pos (measure_ball_pos volume _ (by positivity)).ne'
    measure_ball_lt_top.ne
  obtain ⟨h, hh, hhb⟩ := exists_holomorphic_near (c := S.c) (ρ := S.r) (K := k * S.b)
    (ε := ε / vol) hr (mul_pos hk0 S.b_pos) (div_pos hε hvol0) S.isOpen_W S.ball_sub_W
    (S.contDiffOn_Ψ k) (fun z hz v ↦ S.le_levi_Ψ k hz v) (g := G) hG.contDiffOn
  have hhℂ : ContDiff ℂ ∞ h :=
    contDiffOn_univ.1 ((hh.differentiableOn.analyticOnNhd_of_finiteDimensional
      isOpen_univ).contDiffOn uniqueDiffOn_univ)
  have hhc : ContDiff ℝ ∞ h := hhℂ.restrict_scalars ℝ
  set u : Cn n → ℂ := fun z ↦ θ z * h z with hu
  have huc : ContDiff ℝ ∞ u := (Complex.ofRealCLM.contDiff.comp hθ).mul hhc
  have hus : tsupport u ⊆ closedBall S.c (3 / 2 * S.r) := by
    refine (closure_mono (fun z hz ↦ ?_)).trans hθs
    intro h0
    exact hz (by simp [hu, h0])
  have hfit := S.fitting k (t := 3 / 2 * S.r) (by linarith)
  have hsm := isSmoothSection_extSection hfit (S.𝒜.mem_atlas S.j) huc hus
  have hsub : ∀ j, (S.𝒜.e j).symm '' closedBall (S.𝒜.c j) (4 * S.𝒜.ρ) ⊆ (S.E k).U (S.i j) :=
    S.sub
  obtain ⟨s, hs, hsb⟩ := S.glue (S.E k) S.i hsub (fun j z hz v ↦ S.le_levi_E k j hz v) _ hsm
  refine ⟨s, hs, ?_⟩
  set I : ℝ := ∫ z in ball S.c (2 * S.r), ‖G z - h z‖ ^ 2 * Real.exp (-S.Ψ k z) with hI
  set J : ℝ := ∫ z in ball S.c (3 * S.r),
    ‖conjWirtingerDeriv G z‖ ^ 2 * Real.exp (-S.Ψ k z)
  -- the local step
  have hIJ : I ≤ (k * S.b)⁻¹ * (J + ε) := by
    refine hhb.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_)
      (inv_nonneg.2 (mul_pos hk0 S.b_pos).le))
    have hG2 : ContDiff ℝ 2 G := hG.of_le (by exact WithTop.coe_le_coe.2 le_top)
    have hi : IntegrableOn (fun z ↦ ‖conjWirtingerDeriv G z‖ ^ 2 * Real.exp (-S.Ψ k z))
        (ball S.c (3 * S.r)) := by
      refine (ContinuousOn.integrableOn_compact (isCompact_closedBall S.c (3 * S.r)) ?_).mono_set
        ball_subset_closedBall
      refine ((hG2.of_le one_le_two).continuous_conjWirtingerDeriv.norm.pow 2).continuousOn.mul ?_
      exact ((S.contDiffOn_Ψ k).continuousOn.mono ((closedBall_subset_closedBall
        (by linarith)).trans S.ball_sub_W)).neg.rexp
    rw [integral_add hi (integrableOn_const measure_ball_lt_top.ne), setIntegral_const,
      smul_eq_mul, ← hvol, mul_div_cancel₀ _ hvol0.ne']
  -- the energy
  have hen := S.energy_cut_le k hCe0 hCe hfit huc hus hθ hMz hM hG hGs hh
  -- the global step
  have hGu : tsupport G ⊆ closedBall S.c (3 / 2 * S.r) :=
    hGs.trans (closedBall_subset_closedBall (by linarith))
  have hsmG := isSmoothSection_extSection hfit (S.𝒜.mem_atlas S.j) hG hGu
  obtain ⟨hc1, hb1⟩ := S.integral_cut_le k hθ hθ01 hθs hθ1 hG hGs hhc
  have hsc : ∀ i, ContinuousOn (s i) ((S.E k).U i) := fun i ↦ (hs.1 i).continuousOn
  have hc : ∀ f : (S.E k).ι → X → ℂ, (S.E k).IsSmoothSection f →
      Continuous fun x ↦ ‖(S.E k).val (f - s) x‖ ^ 2 := by
    intro f hf
    refine continuous_norm_sq_val _ (fun i ↦ (hf.1 i).continuousOn.sub (hsc i))
      fun i j x hx ↦ ?_
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, hf.2 i j x hx,
      hs.2.1 i j x hx, mul_sub]
  have htri := integral_norm_sq_val_sub_le (V := V) (S.E k) hc1 (hc _ hsm) (hc _ hsmG)
  have hglue : ∫ x, ‖(S.E k).val (extSection (S.E k) S.i₀ S.e u - s) x‖ ^ 2 ∂V ≤
      S.Cg * (Ce * (M ^ 2 * I)) :=
    hsb.trans (mul_le_mul_of_nonneg_left hen S.Cg_pos.le)
  have htot : ∫ x, ‖(S.E k).val (extSection (S.E k) S.i₀ S.e G - s) x‖ ^ 2 ∂V ≤ C₁ * I := by
    refine htri.trans ((add_le_add (mul_le_mul_of_nonneg_left hb1 zero_le_two)
      (mul_le_mul_of_nonneg_left hglue zero_le_two)).trans_eq ?_)
    rw [hC₁, hI]
    ring
  refine htot.trans ((mul_le_mul_of_nonneg_left hIJ hC₁0).trans_eq ?_)
  have := S.b_pos.ne'
  have := hk0.ne'
  field_simp

end Spot

end FM
