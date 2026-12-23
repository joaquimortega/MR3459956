/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Geometry.Big.LocalData
public import FeketeManifolds.Geometry.Positive.Cutoff
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Lemma 16 for semipositive bundles

The approximation of holomorphic functions by sections near a point of positive curvature where the
section `σ` of `Lᴺ ⊗ A⁻¹` does not vanish: the two-step correction is applied to
`χ(√k z) f(√k z) e^{kq} / σᵐ⁰` at the level `k - N m₀`, and the solution is multiplied by `σᵐ⁰`.

## Implementation notes

The paper gets Lemma 16 for `L` from the singular metric `φ_s` of positive curvature and the
`∂̄` estimate for singular weights. Here the two-step correction of `Big.TwoStep` is applied on
the twist `Lᵏ' ⊗ Aᵐ⁰`, and the factor `σᵐ⁰` returns to `Lᵏ`; no singular weight is used.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Bundle TauCeti
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate

namespace FM

variable {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Cn n) X]

/-- A section of `Lᵏ' ⊗ Aᵐ` times `σᵐ`, where `σ` is a section of `Lᴺ ⊗ A⁻¹`, is a section
of `Lᵏ` for `k = k' + N m`. -/
theorem exists_mul_pow_section (L A : HermitianLineBundle n X) {N m k k' : ℕ}
    (hk : k' + N * m = k) {σ : L.ι × A.ι → X → ℂ} (hσ : σ ∈ ((L.pow N).tensor A.dual).sections)
    {s : L.ι × A.ι → X → ℂ} (hs : s ∈ ((L.pow k').tensor (A.pow m)).sections) :
    ∃ t ∈ (L.pow k).sections, ∀ (l : L.ι) (a : A.ι), ∀ y ∈ L.U l ∩ A.U a,
      t l y = s (l, a) y * σ (l, a) y ^ m := by
  classical
  choose a ha using A.exists_mem_U
  -- the product does not depend on the frame of `A`
  have hind : ∀ (l : L.ι) (b c : A.ι), ∀ y ∈ L.U l, y ∈ A.U b → y ∈ A.U c →
      s (l, b) y * σ (l, b) y ^ m = s (l, c) y * σ (l, c) y ^ m := by
    intro l b c y hl hb hc
    have h1 : s (l, b) y = L.g l l y ^ k' * A.g b c y ^ m * s (l, c) y :=
      hs.2.1 (l, b) (l, c) y ⟨⟨hl, hb⟩, hl, hc⟩
    have h2 : σ (l, b) y = L.g l l y ^ N * A.g c b y * σ (l, c) y :=
      hσ.2.1 (l, b) (l, c) y ⟨⟨hl, hb⟩, hl, hc⟩
    have h3 : A.g b c y * A.g c b y = 1 := by
      rw [A.g_mul b c b y ⟨⟨hb, hc⟩, hb⟩, A.g_self b y hb]
    rw [L.g_self l y hl, one_pow, one_mul] at h1 h2
    have h4 : A.g b c y ^ m * A.g c b y ^ m = 1 := by rw [← mul_pow, h3, one_pow]
    rw [h1, h2, mul_pow]
    linear_combination s (l, c) y * σ (l, c) y ^ m * h4
  set t : L.ι → X → ℂ := fun l y ↦ if y ∈ L.U l then s (l, a y) y * σ (l, a y) y ^ m else 0
    with ht
  have hte : ∀ (l : L.ι) (b : A.ι), ∀ y ∈ L.U l ∩ A.U b,
      t l y = s (l, b) y * σ (l, b) y ^ m := fun l b y hy ↦ by
    simp only [ht]
    rw [ite_eq_left hy.1]
    exact hind l _ _ y hy.1 (ha y) hy.2
  refine ⟨t, ⟨fun l y hy ↦ ?_, fun l l' y hy ↦ ?_, fun l y hy ↦ ite_eq_right hy⟩, hte⟩
  · have hW : IsOpen (L.U l ∩ A.U (a y)) := (L.isOpen_U l).inter (A.isOpen_U _)
    have hyW : y ∈ L.U l ∩ A.U (a y) := ⟨hy, ha y⟩
    have h1 := (hs.1 (l, a y) y hyW).mdifferentiableAt (hW.mem_nhds hyW)
    have h2 := (hσ.1 (l, a y) y hyW).mdifferentiableAt (hW.mem_nhds hyW)
    have h3 : MDifferentiableAt 𝓘(ℂ, Cn n) 𝓘(ℂ)
        (fun z ↦ s (l, a y) z * σ (l, a y) z ^ m) y := h1.mul (h2.pow m)
    refine (h3.congr_of_eventuallyEq ?_).mdifferentiableWithinAt
    filter_upwards [hW.mem_nhds hyW] with z hz
    exact hte l _ z hz
  · have hy1 : y ∈ L.U l ∩ A.U (a y) := ⟨hy.1, ha y⟩
    have hy2 : y ∈ L.U l' ∩ A.U (a y) := ⟨hy.2, ha y⟩
    change t l y = L.g l l' y ^ k * t l' y
    have h1 : s (l, a y) y = L.g l l' y ^ k' * A.g (a y) (a y) y ^ m * s (l', a y) y :=
      hs.2.1 (l, a y) (l', a y) y ⟨hy1, hy2⟩
    have h2 : σ (l, a y) y = L.g l l' y ^ N * A.g (a y) (a y) y * σ (l', a y) y :=
      hσ.2.1 (l, a y) (l', a y) y ⟨hy1, hy2⟩
    rw [hte l _ y hy1, hte l' _ y hy2, h1, h2, A.g_self _ y (ha y), one_pow, mul_one, mul_one,
      mul_pow, ← pow_mul, ← hk, pow_add]
    ring

/-- The pointwise norm of a section of `Lᵏ` which is a product by `σᵐ`. -/
theorem norm_sq_val_mul_pow (L A : HermitianLineBundle n X) {N m k k' : ℕ} (hk : k' + N * m = k)
    {l : L.ι} {a : A.ι} {y : X} (hy : y ∈ L.U l ∩ A.U a) {s σ : L.ι × A.ι → X → ℂ}
    (hs : ∀ i j, ∀ x ∈ ((L.pow k').tensor (A.pow m)).U i ∩ ((L.pow k').tensor (A.pow m)).U j,
      s i x = ((L.pow k').tensor (A.pow m)).g i j x * s j x)
    (hσ : ∀ i j, ∀ x ∈ ((L.pow N).tensor A.dual).U i ∩ ((L.pow N).tensor A.dual).U j,
      σ i x = ((L.pow N).tensor A.dual).g i j x * σ j x)
    {t : L.ι → X → ℂ}
    (ht : ∀ i j, ∀ x ∈ (L.pow k).U i ∩ (L.pow k).U j, t i x = (L.pow k).g i j x * t j x)
    (hty : t l y = s (l, a) y * σ (l, a) y ^ m) :
    ‖(L.pow k).val t y‖ ^ 2 = ‖((L.pow k').tensor (A.pow m)).val s y‖ ^ 2 *
      (‖((L.pow N).tensor A.dual).val σ y‖ ^ 2) ^ m := by
  rw [norm_sq_val_eq (L.pow k) ht (i := l) hy.1,
    norm_sq_val_eq ((L.pow k').tensor (A.pow m)) hs (i := (l, a)) hy,
    norm_sq_val_eq ((L.pow N).tensor A.dual) hσ (i := (l, a)) hy, hty]
  change ‖s (l, a) y * σ (l, a) y ^ m‖ ^ 2 * Real.exp (-(k * L.φ l y)) =
    ‖s (l, a) y‖ ^ 2 * Real.exp (-(k' * L.φ l y + m * A.φ a y)) *
      (‖σ (l, a) y‖ ^ 2 * Real.exp (-(N * L.φ l y + -A.φ a y))) ^ m
  have h : Real.exp (-(k * L.φ l y)) = Real.exp (-(k' * L.φ l y + m * A.φ a y)) *
      Real.exp (-(N * L.φ l y + -A.φ a y)) ^ m := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← hk]
    push_cast
    ring_nf
  rw [h, norm_mul, norm_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm m 2]
  ring

namespace SemiData

variable [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} {L A : HermitianLineBundle n X} {N : ℕ}
  {σ : L.ι × A.ι → X → ℂ} (D : SemiData L A V N σ)

/-- The section `σ` in the chart of the spot. -/
def τ (u : Cn n) : ℂ := σ D.S.i₀ (D.S.e.symm u)

/-- The factor `e^{kq} / σᵐ⁰` in the normal coordinates. -/
def μ (k : ℕ) (z : Cn n) : ℂ :=
  Complex.exp (k * D.𝓒.q D.x z) / D.τ (D.S.c + D.𝓒.A D.x z) ^ D.S.m₀

/-- The function `χ(√k z) f(√k z) e^{kq} / σᵐ⁰` in the chart of the spot. -/
def G (M : ℝ) (k : ℕ) (f : Cn n → ℂ) (u : Cn n) : ℂ :=
  cutFun M k f (D.μ k) ((D.𝓒.A D.x).symm (u - D.S.c))

/-- The smallness of the scale: the data near `x` that are used at the level `k`. -/
structure Scale (M : ℝ) (k : ℕ) (R : ℝ) : Prop where
  one_le : 1 ≤ M
  k_pos : 1 ≤ k
  cube : M ^ 3 ≤ √k
  r₀ : 2 * M < D.𝓜.r₀ * √k
  small : (D.𝓒.C + 1) * (2 * M) < √k * R

/-- The radius `R` is small enough. -/
structure Radius (R mσ : ℝ) : Prop where
  pos : 0 < R
  le_r : R ≤ D.S.r
  sub : closedBall D.S.c R ⊆ D.S.W
  mσ_pos : 0 < mσ
  le_val : ∀ u ∈ closedBall D.S.c R,
    mσ ≤ ‖((L.pow N).tensor A.dual).val σ (D.S.e.symm u)‖ ^ 2

variable {D}

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- A radius as in `SemiData.Radius` exists. -/
theorem exists_radius
    (hσ : σ ∈ ((L.pow N).tensor A.dual).sections) : ∃ R mσ : ℝ, D.Radius R mσ := by
  set F : X → ℝ := fun y ↦ ‖((L.pow N).tensor A.dual).val σ y‖ ^ 2 with hF
  have hFc : Continuous F := continuous_norm_sq_val _ (fun i ↦ (hσ.1 i).continuousOn) hσ.2.1
  have hxs : D.x ∈ (D.𝒜.e (D.𝓒.j D.x)).source := D.𝓒.mem_source D.x rfl
  have hxS : D.x ∈ D.S.e.source := by rw [D.S_e]; exact hxs
  have hec : D.S.e D.x = D.S.c := by rw [D.S_e, D.S_c]
  have hsym : D.S.e.symm D.S.c = D.x := by rw [← hec, D.S.e.left_inv hxS]
  have hFx : 0 < F D.x := by
    have h := norm_sq_val_eq ((L.pow N).tensor A.dual) hσ.2.1 (i := D.S.i₀) (x := D.x) D.x_mem
    rw [hF]
    change 0 < ‖((L.pow N).tensor A.dual).val σ D.x‖ ^ 2
    rw [h]
    exact mul_pos (pow_pos (norm_pos_iff.2 D.σ_ne) 2) (Real.exp_pos _)
  have hc : D.S.c ∈ D.S.W :=
    D.S.ball_sub_W (mem_closedBall_self (by linarith [D.S.r_pos]))
  have htar : D.S.c ∈ D.S.e.target := hc.1
  have hFs : ContinuousAt (fun u ↦ F (D.S.e.symm u)) D.S.c :=
    hFc.continuousAt.comp (D.S.e.continuousAt_symm htar)
  have hev : ∀ᶠ u in 𝓝 D.S.c, F D.x / 2 < F (D.S.e.symm u) ∧ u ∈ D.S.W := by
    refine (hFs.eventually_const_lt ?_).and (D.S.isOpen_W.mem_nhds hc)
    change _ < F (D.S.e.symm D.S.c)
    rw [hsym]
    linarith
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
  have hmono : closedBall D.S.c (min R D.S.r) ⊆ closedBall D.S.c R :=
    closedBall_subset_closedBall (min_le_left _ _)
  exact ⟨min R D.S.r, F D.x / 2, lt_min hR D.S.r_pos, min_le_right _ _,
    fun u hu ↦ (hsub (hmono hu)).2, half_pos hFx, fun u hu ↦ (hsub (hmono hu)).1.le⟩

section Scale

variable {M R mσ : ℝ} {k : ℕ}

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
private theorem sqrt_pos (h : D.Scale M k R) : 0 < √(k : ℝ) :=
  Real.sqrt_pos.2 (by exact_mod_cast h.k_pos)

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- Where the cut-off does not vanish, the point is close to the centre. -/
private theorem norm_le_of_scale (h : D.Scale M k R) {z : Cn n} (hz : ‖√k • z‖ ≤ M) :
    ‖D.𝓒.A D.x z‖ ≤ R / 2 ∧ ‖z‖ ≤ R / (2 * (D.𝓒.C + 1)) ∧ z ∈ ball (0 : Cn n) D.𝓜.r₀ := by
  have hq := sqrt_pos h
  have hC := D.𝓒.one_le_C
  have hM := h.one_le
  rw [norm_smul, Real.norm_of_nonneg hq.le] at hz
  have h2 : (D.𝓒.C + 1) * ‖z‖ ≤ R / 2 := by
    have h3 : (D.𝓒.C + 1) * (√k * ‖z‖) ≤ (D.𝓒.C + 1) * M :=
      mul_le_mul_of_nonneg_left hz (by linarith)
    have h4 := h.small
    have h5 : √k * ((D.𝓒.C + 1) * ‖z‖) ≤ √k * (R / 2) := by linarith
    exact le_of_mul_le_mul_left h5 hq
  refine ⟨?_, ?_, ?_⟩
  · refine ((D.𝓒.A D.x : Cn n →L[ℂ] Cn n).le_opNorm z).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_right
      ((D.𝓒.norm_A_le D.x rfl).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)) h2
  · rw [le_div_iff₀ (by linarith)]
    linarith
  · rw [mem_ball_zero_iff]
    have h6 : √k * ‖z‖ < D.𝓜.r₀ * √k := by linarith [h.r₀]
    rw [mul_comm D.𝓜.r₀] at h6
    exact lt_of_mul_lt_mul_left h6 hq.le

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
private theorem mem_closedBall_of_scale (h : D.Scale M k R) {z : Cn n}
    (hz : ‖√k • z‖ ≤ M) : D.S.c + D.𝓒.A D.x z ∈ closedBall D.S.c (R / 2) := by
  rw [mem_closedBall_iff_norm, add_sub_cancel_left]
  exact (norm_le_of_scale h hz).1

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
private theorem τ_ne_zero (hr : D.Radius R mσ) (hσ : σ ∈ ((L.pow N).tensor A.dual).sections)
    {u : Cn n} (hu : u ∈ closedBall D.S.c R) : D.τ u ≠ 0 := by
  intro h0
  have h1 := hr.le_val u hu
  have hmem := (hr.sub hu).2
  rw [norm_sq_val_eq ((L.pow N).tensor A.dual) hσ.2.1 (i := D.S.i₀) hmem] at h1
  change σ D.S.i₀ (D.S.e.symm u) = 0 at h0
  rw [h0, norm_zero, zero_pow two_ne_zero, zero_mul] at h1
  exact absurd (hr.mσ_pos.trans_le h1) (lt_irrefl 0)

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
private theorem differentiableOn_μ (hr : D.Radius R mσ)
    (hσ : σ ∈ ((L.pow N).tensor A.dual).sections) (k : ℕ) :
    DifferentiableOn ℂ (D.μ k) (ball 0 (R / (D.𝓒.C + 1))) := by
  have hC := D.𝓒.one_le_C
  have heat : D.S.e ∈ atlas (Cn n) X := D.S.𝒜.mem_atlas D.S.j
  have hτ : DifferentiableOn ℂ D.τ D.S.W := by
    exact differentiableOn_comp_symm (hσ.1 D.S.i₀) heat
  intro z hz
  have hmaps : D.S.c + D.𝓒.A D.x z ∈ closedBall D.S.c R := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left]
    refine ((D.𝓒.A D.x : Cn n →L[ℂ] Cn n).le_opNorm z).trans ?_
    have h1 := (le_div_iff₀ (by linarith : (0 : ℝ) < D.𝓒.C + 1)).1 (mem_ball_zero_iff.1 hz).le
    have h2 := mul_le_mul_of_nonneg_right (D.𝓒.norm_A_le D.x rfl) (norm_nonneg z)
    nlinarith [norm_nonneg z]
  have h1 : DifferentiableAt ℂ (fun z ↦ D.τ (D.S.c + D.𝓒.A D.x z)) z :=
    DifferentiableAt.comp (g := D.τ) (f := fun z ↦ D.S.c + D.𝓒.A D.x z) z
      (hτ.differentiableAt (D.S.isOpen_W.mem_nhds (hr.sub hmaps)))
      ((D.𝓒.A D.x).differentiableAt.const_add _)
  have h2 : DifferentiableAt ℂ (fun z ↦ Complex.exp (k * D.𝓒.q D.x z)) z :=
    ((D.𝓒.differentiable_q D.x rfl z).const_mul _).cexp
  have h3 : DifferentiableAt ℂ (fun z ↦ D.τ (D.S.c + D.𝓒.A D.x z) ^ D.S.m₀) z :=
    h1.fun_pow D.S.m₀
  have h4 : D.μ k = fun z ↦ Complex.exp (k * D.𝓒.q D.x z) *
      (D.τ (D.S.c + D.𝓒.A D.x z) ^ D.S.m₀)⁻¹ := funext fun z ↦ div_eq_mul_inv _ _
  rw [h4]
  exact (h2.mul (h3.inv (pow_ne_zero _ (τ_ne_zero hr hσ hmaps)))).differentiableWithinAt

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- The smoothness and the support of `G`. -/
private theorem contDiff_G (h : D.Scale M k R) (hr : D.Radius R mσ)
    (hσ : σ ∈ ((L.pow N).tensor A.dual).sections) {f : Cn n → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 (2 * M))) :
    ContDiff ℝ ∞ (D.G M k f) ∧ tsupport (D.G M k f) ⊆ closedBall D.S.c D.S.r := by
  have hC := D.𝓒.one_le_C
  have hM : 0 < M := one_pos.trans_le h.one_le
  have hq := sqrt_pos h
  have hMr : M < √k * (R / (D.𝓒.C + 1)) := by
    rw [mul_div_assoc', lt_div_iff₀ (by linarith)]
    have := h.small
    nlinarith
  have h1 := contDiff_cutFun hM hq hMr hf (differentiableOn_μ hr hσ k)
  constructor
  · have h2 : ContDiff ℂ ∞ fun u : Cn n ↦ (D.𝓒.A D.x).symm (u - D.S.c) :=
      (D.𝓒.A D.x).symm.contDiff.comp (contDiff_id.sub contDiff_const)
    exact h1.comp (h2.restrict_scalars ℝ)
  · refine closure_minimal (fun u hu ↦ ?_) isClosed_closedBall
    set z := (D.𝓒.A D.x).symm (u - D.S.c) with hz
    have hzM : ‖√k • z‖ ≤ M := by
      by_contra hlt
      exact hu (cutFun_eq_zero hM (le_of_lt (not_le.1 hlt)))
    have hu' : u = D.S.c + D.𝓒.A D.x z := by
      rw [hz, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
    rw [hu']
    have h3 := mem_closedBall_of_scale h hzM
    exact closedBall_subset_closedBall (by linarith [hr.le_r, hr.pos]) h3

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- The weight in the normal coordinates, at the scale `M`. -/
private theorem weight_scale (h : D.Scale M k R) {z : Cn n} (hz : ‖√k • z‖ ≤ M) :
    |k * (L.φ D.S.i₀.1 (D.S.e.symm (D.S.c + D.𝓒.A D.x z)) - 2 * (D.𝓒.q D.x z).re) -
      ‖√k • z‖ ^ 2| ≤ D.𝓒.C := by
  have hC := D.𝓒.one_le_C
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hq := sqrt_pos h
  have hz' := (norm_le_of_scale h hz).2.2
  have hw := (D.𝓒.weight D.x rfl z (ball_subset_ball D.r₀_le hz')).1
  have hpt : (D.𝒜.e (D.𝓒.j D.x)).symm (D.𝒜.e (D.𝓒.j D.x) D.x + D.𝓒.A D.x z) =
      D.S.e.symm (D.S.c + D.𝓒.A D.x z) := by rw [D.S_e, D.S_c]
  rw [hpt, ← D.S_i] at hw
  have hsq : ‖√k • z‖ ^ 2 = k * ‖z‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hq.le, mul_pow, Real.sq_sqrt hk]
  rw [hsq, ← mul_sub, abs_mul, abs_of_nonneg hk]
  refine (mul_le_mul_of_nonneg_left hw hk).trans ?_
  have h3 : (k : ℝ) * ‖z‖ ^ 3 ≤ 1 := by
    have h4 : (√k * ‖z‖) ^ 3 ≤ √k := by
      refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 3) h.cube
      rwa [norm_smul, Real.norm_of_nonneg hq.le] at hz
    have h6 : √k * (k * ‖z‖ ^ 3) = (√k * ‖z‖) ^ 3 := by
      rw [mul_pow, pow_succ (√(k : ℝ)) 2, Real.sq_sqrt hk]
      ring
    have h5 : √k * (k * ‖z‖ ^ 3) ≤ √k * 1 := by
      rw [h6, mul_one]
      exact h4
    exact le_of_mul_le_mul_left h5 hq
  calc (k : ℝ) * (D.𝓒.C * ‖z‖ ^ 3) = D.𝓒.C * (k * ‖z‖ ^ 3) := by ring
    _ ≤ D.𝓒.C * 1 := mul_le_mul_of_nonneg_left h3 (by linarith)
    _ = D.𝓒.C := mul_one _

end Scale

end SemiData

namespace SemiData

variable [CompactSpace X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} {L A : HermitianLineBundle n X} {N : ℕ}
  {σ : L.ι × A.ι → X → ℂ} {D : SemiData L A V N σ} {M R mσ : ℝ} {k : ℕ}

/-- The sphere is a null set. -/
private theorem ball_ae_eq_closedBall_Cn (a : Cn n) {r : ℝ} (hr : 0 < r) :
    (ball a r : Set (Cn n)) =ᵐ[volume] closedBall a r := by
  rcases subsingleton_or_nontrivial (Cn n) with h | h
  · have : ball a r = closedBall a r := by
      ext x
      rw [Subsingleton.elim x a]
      simp [hr, hr.le]
    rw [this]
  · exact ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume a r).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- The determinant of the linear change of variables is bounded. -/
private theorem abs_det_le (D : SemiData L A V N σ) :
    |((D.𝓒.A D.x : Cn n →L[ℂ] Cn n).restrictScalars ℝ).det| ≤ D.𝓒.C ^ (2 * n) := by
  set T : Cn n →L[ℝ] Cn n := (D.𝓒.A D.x : Cn n →L[ℂ] Cn n).restrictScalars ℝ
  have hC : 0 < D.𝓒.C := zero_lt_one.trans_le D.𝓒.one_le_C
  have hsub : T '' ball (0 : Cn n) 1 ⊆ ball 0 D.𝓒.C := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff] at hz ⊢
    refine ((D.𝓒.A D.x : Cn n →L[ℂ] Cn n).le_opNorm z).trans_lt ?_
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (D.𝓒.norm_A_le D.x rfl) (norm_nonneg _))
      (mul_lt_of_lt_one_right hC hz)
  have h := measureReal_mono (μ := volume) hsub measure_ball_lt_top.ne
  have himg : volume.real (T '' ball (0 : Cn n) 1) =
      |T.det| * volume.real (ball (0 : Cn n) 1) := by
    rw [measureReal_def, Measure.addHaar_image_continuousLinearMap, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def]
  rw [himg, volumeReal_ball_Cn 0 hC, mul_comm (volume.real _) (D.𝓒.C ^ _)] at h
  exact le_of_mul_le_mul_right h (ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne)

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
private theorem mem_ball_μ (h : D.Scale M k R) (hr : D.Radius R mσ) {z : Cn n}
    (hz : ‖√k • z‖ ≤ M) : z ∈ ball (0 : Cn n) (R / (D.𝓒.C + 1)) := by
  have hC := D.𝓒.one_le_C
  have hR := hr.pos
  rw [mem_ball_zero_iff]
  exact (norm_le_of_scale h hz).2.1.trans_lt
    (div_lt_div_of_pos_left hR (by linarith) (by linarith))

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
private theorem contDiff_cut (h : D.Scale M k R) (hr : D.Radius R mσ)
    (hσ : σ ∈ ((L.pow N).tensor A.dual).sections) {f : Cn n → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 (2 * M))) : ContDiff ℝ ∞ (cutFun M k f (D.μ k)) := by
  have hC := D.𝓒.one_le_C
  refine contDiff_cutFun (one_pos.trans_le h.one_le) (sqrt_pos h) ?_ hf
    (differentiableOn_μ hr hσ k)
  rw [mul_div_assoc', lt_div_iff₀ (by linarith)]
  have := h.small
  have := h.one_le
  nlinarith

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- `∂̄G` at a point of the small ball. -/
private theorem norm_dbar_G_le (h : D.Scale M k R) (hr : D.Radius R mσ)
    (hσ : σ ∈ ((L.pow N).tensor A.dual).sections) {f : Cn n → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 (2 * M))) {Cχ : ℝ} (hCχ : 0 ≤ Cχ)
    (hχ : ∀ w : Cn n, ‖fderiv ℝ (cutoff M) w‖ ≤ Cχ / M) {z : Cn n} (hz : ‖√k • z‖ ≤ M) :
    ‖conjWirtingerDeriv (D.G M k f) (D.S.c + D.𝓒.A D.x z)‖ ≤
      D.𝓒.C * (√k * (Cχ / M) * (‖f (√k • z)‖ * ‖D.μ k z‖)) := by
  have hM : 0 < M := one_pos.trans_le h.one_le
  set u := D.S.c + D.𝓒.A D.x z
  set z₀ : Cn n → Cn n := fun u ↦ (D.𝓒.A D.x).symm (u - D.S.c)
  have hzu : z₀ u = z := by
    change (D.𝓒.A D.x).symm (D.S.c + D.𝓒.A D.x z - D.S.c) = z
    rw [add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]
  have hz₀d : DifferentiableAt ℂ z₀ u :=
    (D.𝓒.A D.x).symm.differentiableAt.comp u (differentiableAt_id.sub_const _)
  have h1 := norm_conjWirtingerDeriv_comp_le (u := cutFun M k f (D.μ k)) (F := z₀) (w := u)
    ((contDiff_cut h hr hσ hf).contDiffAt.differentiableAt (by simp)) hz₀d
  have h2 : ‖fderiv ℂ z₀ u‖ ≤ D.𝓒.C := by
    have : HasFDerivAt z₀ ((D.𝓒.A D.x).symm : Cn n →L[ℂ] Cn n) u := by
      have h3 := ((D.𝓒.A D.x).symm : Cn n →L[ℂ] Cn n).hasFDerivAt.comp u
        ((hasFDerivAt_id (𝕜 := ℂ) u).sub_const D.S.c)
      rwa [ContinuousLinearMap.comp_id] at h3
    rw [this.fderiv]
    exact D.𝓒.norm_A_symm_le D.x rfl
  have h3 := norm_conjWirtingerDeriv_cutFun_le hM hf (differentiableOn_μ hr hσ k) hχ
    (mem_ball_μ h hr hz) hz
  rw [hzu] at h1
  change ‖conjWirtingerDeriv (cutFun M k f (D.μ k) ∘ z₀) u‖ ≤ _
  refine h1.trans ((mul_le_mul h3 h2 (norm_nonneg _) ?_).trans_eq (mul_comm _ _))
  have := hCχ
  positivity

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- `|μ|² e^{-Ψ}` is at most a Gaussian. -/
private theorem norm_μ_sq_le (h : D.Scale M k R) (hr : D.Radius R mσ)
    (hσ : σ ∈ ((L.pow N).tensor A.dual).sections) {k' : ℕ} (hk : k' + N * D.S.m₀ = k)
    {z : Cn n} (hz : ‖√k • z‖ ≤ M) :
    ‖D.μ k z‖ ^ 2 * Real.exp (-D.S.Ψ k' (D.S.c + D.𝓒.A D.x z)) ≤
      Real.exp D.𝓒.C * Real.exp (-‖√k • z‖ ^ 2) / mσ ^ D.S.m₀ := by
  set u := D.S.c + D.𝓒.A D.x z with hu
  have huR : u ∈ closedBall D.S.c R :=
    closedBall_subset_closedBall (by linarith [hr.pos]) (mem_closedBall_of_scale h hz)
  have huW := hr.sub huR
  have hmσ := hr.mσ_pos
  have hτ0 : D.τ u ≠ 0 := τ_ne_zero hr hσ huR
  set φ₁ := L.φ D.S.i₀.1 (D.S.e.symm u) with hφ₁
  set φ₂ := A.φ D.S.i₀.2 (D.S.e.symm u) with hφ₂
  set P : ℝ := (‖D.τ u‖ ^ 2 * Real.exp (-(N * φ₁ + -φ₂))) ^ D.S.m₀ with hP
  have hval : mσ ^ D.S.m₀ ≤ P := by
    refine pow_le_pow_left₀ hmσ.le ((hr.le_val u huR).trans_eq ?_) _
    exact norm_sq_val_eq ((L.pow N).tensor A.dual) hσ.2.1 (i := D.S.i₀) huW.2
  have hP0 : 0 < P := (pow_pos hmσ _).trans_le hval
  have heq : ‖D.μ k z‖ ^ 2 * Real.exp (-D.S.Ψ k' u) =
      Real.exp (2 * (k * (D.𝓒.q D.x z).re) - k * φ₁) / P := by
    have h1 : ‖D.μ k z‖ = Real.exp (k * (D.𝓒.q D.x z).re) / ‖D.τ u‖ ^ D.S.m₀ := by
      rw [μ, norm_div, norm_pow, Complex.norm_exp]
      congr 2
      simp
    have h2 : Real.exp (-D.S.Ψ k' u) * P =
        (‖D.τ u‖ ^ D.S.m₀) ^ 2 * Real.exp (-(k * φ₁)) := by
      have h4 : Real.exp (-(k * φ₁)) = Real.exp (-D.S.Ψ k' u) *
          Real.exp (-(N * φ₁ + -φ₂)) ^ D.S.m₀ := by
        rw [D.S.Ψ_apply, ← hφ₁, ← hφ₂, ← Real.exp_natCast_mul, ← Real.exp_add, ← hk]
        push_cast
        ring_nf
      rw [h4, hP, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 D.S.m₀]
      ring
    have h3 : ‖D.τ u‖ ^ D.S.m₀ ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hτ0)
    have h5 : Real.exp (2 * (k * (D.𝓒.q D.x z).re) - k * φ₁) =
        Real.exp (k * (D.𝓒.q D.x z).re) ^ 2 * Real.exp (-(k * φ₁)) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      push_cast
      ring_nf
    rw [eq_div_iff hP0.ne', mul_assoc, h2, h1, div_pow, h5]
    field_simp
  rw [heq]
  refine div_le_div₀ (by positivity) ?_ (pow_pos hmσ _) hval
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := (abs_le.1 (weight_scale h hz)).1
  rw [← hu, ← hφ₁] at h1
  linarith

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- The integrand of the energy of `G` at a point of the small ball. -/
private theorem energy_point_le (h : D.Scale M k R) (hr : D.Radius R mσ)
    (hσ : σ ∈ ((L.pow N).tensor A.dual).sections) {f : Cn n → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 (2 * M))) {Cχ : ℝ} (hCχ : 0 ≤ Cχ)
    (hχ : ∀ w : Cn n, ‖fderiv ℝ (cutoff M) w‖ ≤ Cχ / M) {k' : ℕ} (hk : k' + N * D.S.m₀ = k)
    {z : Cn n} (hz : ‖√k • z‖ ≤ M) :
    ‖conjWirtingerDeriv (D.G M k f) (D.S.c + D.𝓒.A D.x z)‖ ^ 2 *
        Real.exp (-D.S.Ψ k' (D.S.c + D.𝓒.A D.x z)) ≤
      D.𝓒.C ^ 2 * Cχ ^ 2 * Real.exp D.𝓒.C / mσ ^ D.S.m₀ * (k / M ^ 2) *
        (‖f (√k • z)‖ ^ 2 * Real.exp (-‖√k • z‖ ^ 2)) := by
  have hC := D.𝓒.one_le_C
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hd := norm_dbar_G_le h hr hσ hf hCχ hχ hz
  have hμ := norm_μ_sq_le h hr hσ hk hz
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hd 2)
    (Real.exp_nonneg _)).trans ?_
  have h4 : (D.𝓒.C * (√k * (Cχ / M) * (‖f (√k • z)‖ * ‖D.μ k z‖))) ^ 2 *
      Real.exp (-D.S.Ψ k' (D.S.c + D.𝓒.A D.x z)) =
        D.𝓒.C ^ 2 * Cχ ^ 2 * (k / M ^ 2) * ‖f (√k • z)‖ ^ 2 *
          (‖D.μ k z‖ ^ 2 * Real.exp (-D.S.Ψ k' (D.S.c + D.𝓒.A D.x z))) := by
    simp only [mul_pow, div_pow, Real.sq_sqrt hk0]
    ring
  rw [h4]
  have h0 : 0 ≤ D.𝓒.C ^ 2 * Cχ ^ 2 * (k / M ^ 2) * ‖f (√k • z)‖ ^ 2 := by positivity
  exact (mul_le_mul_of_nonneg_left hμ h0).trans_eq (by ring)

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- `∂̄G` vanishes away from the small ball. -/
private theorem dbar_G_eq_zero (h : D.Scale M k R) {f : Cn n → ℂ} {u : Cn n}
    (hu : M < ‖√k • (D.𝓒.A D.x).symm (u - D.S.c)‖) : conjWirtingerDeriv (D.G M k f) u = 0 := by
  have hM : 0 < M := one_pos.trans_le h.one_le
  have h1 : D.G M k f =ᶠ[𝓝 u] 0 := by
    have ho : IsOpen {u : Cn n | M < ‖√k • (D.𝓒.A D.x).symm (u - D.S.c)‖} := by
      have h2 : Continuous fun u : Cn n ↦ (D.𝓒.A D.x).symm (u - D.S.c) :=
        (D.𝓒.A D.x).symm.continuous.comp (continuous_id.sub continuous_const)
      have h3 : Continuous fun v : Cn n ↦ ‖√(k : ℝ) • v‖ :=
        continuous_norm.comp (continuous_const_smul (√(k : ℝ)))
      exact isOpen_lt continuous_const (h3.comp h2)
    filter_upwards [ho.mem_nhds hu] with v hv
    exact cutFun_eq_zero hM (le_of_lt hv)
  exact conjWirtingerDeriv_eq_zero_of_eventuallyEq h1

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- The change of variables `u = c + A z`, `w = √k z`: an integral over the chart of a function
that is controlled in the small ball and vanishes outside it. -/
private theorem setIntegral_scale_le (h : D.Scale M k R) (hr : D.Radius R mσ) {F g : Cn n → ℝ}
    {K : ℝ} (hF : ∀ u, 0 ≤ F u)
    (hFsupp : ∀ u, M < ‖√k • (D.𝓒.A D.x).symm (u - D.S.c)‖ → F u = 0)
    (hbound : ∀ z : Cn n, ‖√k • z‖ ≤ M → F (D.S.c + D.𝓒.A D.x z) ≤ K * g (√k • z))
    (hg : ContinuousOn g (closedBall 0 M)) :
    ∫ u in ball D.S.c (3 * D.S.r), F u ≤
      D.𝓒.C ^ (2 * n) * K * (((k : ℝ) ^ n)⁻¹ * ∫ w in ball (0 : Cn n) M, g w) := by
  have hM : 0 < M := one_pos.trans_le h.one_le
  have hq := sqrt_pos h
  have hC : 0 < D.𝓒.C := zero_lt_one.trans_le D.𝓒.one_le_C
  set T : Cn n →L[ℝ] Cn n := (D.𝓒.A D.x : Cn n →L[ℂ] Cn n).restrictScalars ℝ
  set B : Set (Cn n) := closedBall 0 (M / √k) with hB
  have hBz : ∀ z : Cn n, z ∈ B ↔ ‖√k • z‖ ≤ M := by
    intro z
    rw [hB, mem_closedBall_zero_iff, le_div_iff₀ hq, norm_smul, Real.norm_of_nonneg hq.le,
      mul_comm]
  set aff : Cn n → Cn n := fun z ↦ D.S.c + T z
  have hinj : InjOn aff B := fun z _ z' _ h ↦ (D.𝓒.A D.x).injective (add_left_cancel h)
  have hder : ∀ z ∈ B, HasFDerivWithinAt aff T B z := fun z _ ↦
    (T.hasFDerivAt.const_add _).hasFDerivWithinAt
  have himg : aff '' B ⊆ ball D.S.c (3 * D.S.r) := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 := mem_closedBall_of_scale h ((hBz z).1 hz)
    change D.S.c + D.𝓒.A D.x z ∈ _
    rw [mem_closedBall] at h1
    rw [mem_ball]
    linarith [hr.le_r, hr.pos, D.S.r_pos]
  have hzero : ∀ u ∈ ball D.S.c (3 * D.S.r) \ aff '' B, F u = 0 := by
    intro u hu
    refine hFsupp u (lt_of_not_ge fun h2 ↦ hu.2 ⟨_, (hBz _).2 h2, ?_⟩)
    change D.S.c + D.𝓒.A D.x ((D.𝓒.A D.x).symm (u - D.S.c)) = u
    rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball himg hzero,
    integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_closedBall hder hinj]
  have hgi : IntegrableOn (fun z : Cn n ↦ g (√k • z)) B :=
    (hg.comp (continuous_const_smul _).continuousOn fun z hz ↦
      mem_closedBall_zero_iff.2 ((hBz z).1 hz)).integrableOn_compact (isCompact_closedBall _ _)
  have h1 : ∫ z in B, |T.det| • F (aff z) ≤ ∫ z in B, D.𝓒.C ^ (2 * n) * (K * g (√k • z)) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun z ↦
      smul_nonneg (abs_nonneg _) (hF _)) ((hgi.const_mul K).const_mul _) ?_
    refine ae_restrict_of_forall_mem measurableSet_closedBall fun z hz ↦ ?_
    change |T.det| * F (D.S.c + D.𝓒.A D.x z) ≤ _
    exact mul_le_mul (abs_det_le D) (hbound z ((hBz z).1 hz)) (hF _) (pow_nonneg hC.le _)
  refine h1.trans (le_of_eq ?_)
  have h2 : ∫ z in B, g (√k • z) = ((k : ℝ) ^ n)⁻¹ * ∫ w in ball (0 : Cn n) M, g w := by
    rw [hB, ← setIntegral_congr_set (ball_ae_eq_closedBall_Cn (0 : Cn n) (div_pos hM hq)),
      setIntegral_ball_comp_sqrt hq (M / √k) g, mul_div_cancel₀ M hq.ne']
  rw [integral_const_mul, integral_const_mul, h2, mul_assoc]

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- The energy of `G`. -/
private theorem energy_G_le (h : D.Scale M k R) (hr : D.Radius R mσ)
    (hσ : σ ∈ ((L.pow N).tensor A.dual).sections) {f : Cn n → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 (2 * M))) {Cχ : ℝ} (hCχ : 0 ≤ Cχ)
    (hχ : ∀ w : Cn n, ‖fderiv ℝ (cutoff M) w‖ ≤ Cχ / M) {k' : ℕ} (hk : k' + N * D.S.m₀ = k) :
    ∫ u in ball D.S.c (3 * D.S.r),
        ‖conjWirtingerDeriv (D.G M k f) u‖ ^ 2 * Real.exp (-D.S.Ψ k' u) ≤
      D.𝓒.C ^ (2 * n) * D.𝓒.C ^ 2 * Cχ ^ 2 * Real.exp D.𝓒.C / mσ ^ D.S.m₀ *
        (k / (M ^ 2 * k ^ n)) *
          ∫ w in ball (0 : Cn n) M, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2) := by
  have hM : 0 < M := one_pos.trans_le h.one_le
  have hgc : ContinuousOn (fun w ↦ ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) (closedBall (0 : Cn n) M) :=
    ((hf.continuousOn.mono (closedBall_subset_ball (by linarith))).norm.pow 2).mul
      (Real.continuous_exp.comp (continuous_norm.pow 2).neg).continuousOn
  refine (setIntegral_scale_le h hr (fun u ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
    (fun u hu ↦ ?_) (fun z hz ↦ energy_point_le h hr hσ hf hCχ hχ hk hz) hgc).trans_eq ?_
  · rw [dbar_G_eq_zero h hu, norm_zero, zero_pow two_ne_zero, zero_mul]
  · ring

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
private theorem eventually_scale {R mσ : ℝ} (hr : D.Radius R mσ) {M : ℝ} (hM : 1 ≤ M) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k, k₀ ≤ k → D.Scale M k R ∧ 2 * N * D.S.m₀ + 1 ≤ k := by
  have hsq : Tendsto (fun k : ℕ ↦ Real.sqrt k) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ k : ℕ in atTop, D.Scale M k R ∧ 2 * N * D.S.m₀ + 1 ≤ k := by
    filter_upwards [eventually_ge_atTop (2 * N * D.S.m₀ + 1), hsq.eventually_ge_atTop (M ^ 3),
      (hsq.const_mul_atTop D.𝓜.r₀_pos).eventually_gt_atTop (2 * M),
      (hsq.atTop_mul_const hr.pos).eventually_gt_atTop ((D.𝓒.C + 1) * (2 * M))]
      with k h1 h2 h3 h4
    exact ⟨⟨hM, le_trans (Nat.le_add_left 1 _) h1, h2, h3, h4⟩, h1⟩
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hev
  exact ⟨max k₀ 1, le_max_right _ _, fun k hk ↦ hk₀ k ((le_max_left _ _).trans hk)⟩

private theorem continuousOn_gauss {M : ℝ} (hM : 0 < M) {f : Cn n → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 (2 * M))) :
    ContinuousOn (fun w ↦ ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) (closedBall (0 : Cn n) M) :=
  ((hf.continuousOn.mono (closedBall_subset_ball (by linarith))).norm.pow 2).mul
    (Real.continuous_exp.comp (continuous_norm.pow 2).neg).continuousOn

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- If `f` vanishes on the ball, the zero section approximates it. -/
private theorem isApprox_zero {M : ℝ} (hM : 0 < M) {f : Cn n → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 (2 * M)))
    (hI : ∫ w in ball (0 : Cn n) M, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2) = 0) (k : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) : D.𝓜.IsApprox D.x k M (cutoff M) f ((L.pow k).val 0) ε := by
  have hfi : IntegrableOn (fun w ↦ ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) (ball (0 : Cn n) M) :=
    ((continuousOn_gauss hM hf).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have h0 : (L.pow k).val 0 = 0 := by
    funext y
    simp [HermitianLineBundle.val]
  have hloc : ∀ w, D.𝓜.loc D.x k ((L.pow k).val 0) w = 0 := fun w ↦ by
    rw [h0, LocalModel.loc, Pi.zero_apply, mul_zero]
  constructor
  · refine le_trans ?_ (hI.le.trans hε)
    simp only [hloc, sub_zero]
    refine integral_mono_of_nonneg (Eventually.of_forall fun w ↦ by positivity) hfi
      (Eventually.of_forall fun w ↦ mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoff_nonneg M w)]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_le_one M w)
  · rw [h0]
    simpa using hε

omit [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
private theorem isSmooth_ext {M : ℝ} {k : ℕ} {R mσ : ℝ} (h : D.Scale M k R)
    (hr : D.Radius R mσ) (hσ : σ ∈ ((L.pow N).tensor A.dual).sections) {f : Cn n → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 (2 * M))) (k' : ℕ) :
    (D.S.E k').IsSmoothSection (extSection (D.S.E k') D.S.i₀ D.S.e (D.G M k f)) :=
  isSmoothSection_extSection (D.S.fitting k' (t := D.S.r) (by linarith [D.S.r_pos]))
    (D.S.𝒜.mem_atlas D.S.j) (contDiff_G h hr hσ hf).1 (contDiff_G h hr hσ hf).2

/-- The squared norm of the error of the two-step correction. -/
private def errSq (D : SemiData L A V N σ) (M : ℝ) (k k' : ℕ) (f : Cn n → ℂ)
    (s' : (D.S.E k').ι → X → ℂ) (y : X) : ℝ :=
  ‖(D.S.E k').val (extSection (D.S.E k') D.S.i₀ D.S.e (D.G M k f) - s') y‖ ^ 2

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
private theorem continuous_errSq {M : ℝ} {k k' : ℕ} {f : Cn n → ℂ}
    (hsm : (D.S.E k').IsSmoothSection (extSection (D.S.E k') D.S.i₀ D.S.e (D.G M k f)))
    {s' : (D.S.E k').ι → X → ℂ} (hs' : s' ∈ (D.S.E k').sections) :
    Continuous (D.errSq M k k' f s') := by
  refine continuous_norm_sq_val _ (fun i ↦ (hsm.1 i).continuousOn.sub (hs'.1 i).continuousOn)
    fun i j y hy ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, hsm.2 i j y hy,
    hs'.2.1 i j y hy, mul_sub]

omit [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- The pointwise error on the ball. -/
private theorem loc_sub_le {M : ℝ} {k k' : ℕ} {R mσ Bσ : ℝ} (h : D.Scale M k R)
    (hr : D.Radius R mσ) (hσ : σ ∈ ((L.pow N).tensor A.dual).sections)
    (hB : ∀ y, ‖((L.pow N).tensor A.dual).val σ y‖ ^ 2 ≤ Bσ) (hkk : k' + N * D.S.m₀ = k)
    {f : Cn n → ℂ} (hf : DifferentiableOn ℂ f (ball 0 (2 * M)))
    {s' : (D.S.E k').ι → X → ℂ} (hs' : s' ∈ (D.S.E k').sections) {t : (L.pow k).ι → X → ℂ}
    (ht : t ∈ (L.pow k).sections)
    (htf : ∀ (l : L.ι) (a : A.ι), ∀ y ∈ L.U l ∩ A.U a,
      t l y = s' (l, a) y * σ (l, a) y ^ D.S.m₀)
    {w : Cn n} (hw : w ∈ ball (0 : Cn n) M) :
    ‖(cutoff M w : ℂ) * f w - D.𝓜.loc D.x k ((L.pow k).val t) w‖ ^ 2 * Real.exp (-‖w‖ ^ 2) ≤
      Real.exp D.𝓒.C * Bσ ^ D.S.m₀ * D.errSq M k k' f s' (D.𝓜.T₀ D.x ((√k)⁻¹ • w)) := by
  have hsm := isSmooth_ext h hr hσ hf k'
  set g := extSection (D.S.E k') D.S.i₀ D.S.e (D.G M k f) with hg
  have hR := hr.pos
  set m := D.S.m₀ with hm
  have hq := sqrt_pos h
  set z := (√k)⁻¹ • w with hz
  have hwz : √k • z = w := by rw [hz, smul_inv_smul₀ hq.ne']
  have hzM : ‖√k • z‖ ≤ M := by
    rw [hwz]
    exact (mem_ball_zero_iff.1 hw).le
  have hpt := norm_le_of_scale h hzM
  set y := D.𝓜.T₀ D.x z with hy
  set u := D.S.c + D.𝓒.A D.x z with hu
  have huR : u ∈ closedBall D.S.c R :=
    closedBall_subset_closedBall (by linarith) (mem_closedBall_of_scale h hzM)
  have huW := hr.sub huR
  have hyu : y = D.S.e.symm u := by rw [hy, D.T_eq, hu, D.S_e, D.S_c]
  have hys : y ∈ D.S.e.source := hyu ▸ D.S.e.map_target huW.1
  have heu : D.S.e y = u := by rw [hyu, D.S.e.right_inv huW.1]
  have hyU : y ∈ L.U D.S.i₀.1 ∩ A.U D.S.i₀.2 := hyu ▸ huW.2
  have hτ0 : D.τ u ≠ 0 := τ_ne_zero hr hσ huR
  have hgy : g D.S.i₀ y = D.G M k f u := by
    have hyE : y ∈ (D.S.E k').U D.S.i₀ := hyU
    simp only [hg, extSection]
    rw [ite_eq_left ⟨hyE, hyE, hys⟩, (D.S.E k').g_self _ y hyE, one_mul, heu]
  have hty : t D.S.i₀.1 y = s' D.S.i₀ y * D.τ u ^ m := by
    rw [htf D.S.i₀.1 D.S.i₀.2 y hyU]
    change _ * σ D.S.i₀ y ^ m = _ * σ D.S.i₀ (D.S.e.symm u) ^ m
    rw [← hyu]
    rfl
  have hloc : D.𝓜.loc D.x k ((L.pow k).val t) w =
      s' D.S.i₀ y * D.τ u ^ m * Complex.exp (-k * D.𝓒.q D.x z) := by
    have h1 := D.frame_eq z hpt.2.2 k t ht
    rw [← D.S_i, ← hy, hty] at h1
    exact h1
  have hχf : (cutoff M w : ℂ) * f w =
      g D.S.i₀ y * D.τ u ^ m * Complex.exp (-k * D.𝓒.q D.x z) := by
    have h1 : (D.𝓒.A D.x).symm (u - D.S.c) = z := by
      rw [hu, add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]
    rw [hgy, G, h1, cutFun, hwz, μ, ← hu, neg_mul, Complex.exp_neg]
    have := Complex.exp_ne_zero (k * D.𝓒.q D.x z)
    have := pow_ne_zero m hτ0
    rw [← hm]
    field_simp
  have hΦy : D.errSq M k k' f s' y = ‖g D.S.i₀ y - s' D.S.i₀ y‖ ^ 2 *
      Real.exp (-(k' * L.φ D.S.i₀.1 y + m * A.φ D.S.i₀.2 y)) := by
    refine norm_sq_val_eq (D.S.E k') (fun i j x hx ↦ ?_) (i := D.S.i₀) hyU
    change g i x - s' i x = (D.S.E k').g i j x * (g j x - s' j x)
    rw [hsm.2 i j x hx, hs'.2.1 i j x hx, mul_sub]
  have hFy : ‖((L.pow N).tensor A.dual).val σ y‖ ^ 2 = ‖D.τ u‖ ^ 2 *
      Real.exp (-(N * L.φ D.S.i₀.1 y + -A.φ D.S.i₀.2 y)) := by
    have h1 := norm_sq_val_eq ((L.pow N).tensor A.dual) hσ.2.1 (i := D.S.i₀) (x := y) hyU
    change _ = ‖σ D.S.i₀ (D.S.e.symm u)‖ ^ 2 * _
    rw [← hyu]
    exact h1
  have hexp : Real.exp (-(2 * (k * (D.𝓒.q D.x z).re))) * Real.exp (-‖w‖ ^ 2) ≤
      Real.exp D.𝓒.C * Real.exp (-(k * L.φ D.S.i₀.1 y)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := (abs_le.1 (weight_scale h hzM)).2
    rw [← hu, ← hyu, hwz] at h1
    linarith
  have hprod : D.errSq M k k' f s' y * (‖((L.pow N).tensor A.dual).val σ y‖ ^ 2) ^ m =
      ‖g D.S.i₀ y - s' D.S.i₀ y‖ ^ 2 * (‖D.τ u‖ ^ m) ^ 2 *
        Real.exp (-(k * L.φ D.S.i₀.1 y)) := by
    have h1 : Real.exp (-(k * L.φ D.S.i₀.1 y)) =
        Real.exp (-(k' * L.φ D.S.i₀.1 y + m * A.φ D.S.i₀.2 y)) *
          Real.exp (-(N * L.φ D.S.i₀.1 y + -A.φ D.S.i₀.2 y)) ^ m := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ← hkk]
      push_cast
      ring_nf
    rw [hΦy, hFy, h1, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 m]
    ring
  have hlhs : ‖(cutoff M w : ℂ) * f w - D.𝓜.loc D.x k ((L.pow k).val t) w‖ ^ 2 =
      ‖g D.S.i₀ y - s' D.S.i₀ y‖ ^ 2 * (‖D.τ u‖ ^ m) ^ 2 *
        Real.exp (-(2 * (k * (D.𝓒.q D.x z).re))) := by
    rw [hχf, hloc, ← sub_mul, ← sub_mul, norm_mul, norm_mul, norm_pow, Complex.norm_exp,
      mul_pow, mul_pow, ← Real.exp_natCast_mul]
    congr 2
    simp
  rw [hlhs, mul_assoc]
  refine (mul_le_mul_of_nonneg_left hexp (by positivity)).trans ?_
  have hΦ0 : 0 ≤ D.errSq M k k' f s' y := sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (hB y) m) hΦ0
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h1
    (Real.exp_nonneg D.𝓒.C)).trans_eq (by ring))
  rw [hprod]
  ring

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
/-- The extension of `G` vanishes outside the small ball. -/
private theorem val_ext_eq_zero {M : ℝ} (hM : 0 < M) {k k' : ℕ} {R : ℝ} (h : D.Scale M k R)
    {f : Cn n → ℂ}
    (hGs : tsupport (D.G M k f) ⊆ closedBall D.S.c D.S.r) {y : X}
    (hy : y ∉ D.𝓜.T D.x k '' ball 0 M) :
    (D.S.E k').val (extSection (D.S.E k') D.S.i₀ D.S.e (D.G M k f)) y = 0 := by
  classical
  have hfit := D.S.fitting k' (t := D.S.r) (by linarith [D.S.r_pos])
  have hq := sqrt_pos h
  have h1 := norm_sq_val_extSection hfit hGs y
  have h2 : ‖(D.S.E k').val (extSection (D.S.E k') D.S.i₀ D.S.e (D.G M k f)) y‖ ^ 2 = 0 := by
    rw [h1]
    split_ifs with hys
    swap
    · rfl
    have h3 : D.G M k f (D.S.e y) = 0 := by
      by_contra h4
      set z := (D.𝓒.A D.x).symm (D.S.e y - D.S.c) with hz
      have hzM : ‖√k • z‖ < M := by
        by_contra h5
        exact h4 (cutFun_eq_zero hM (not_lt.1 h5))
      refine hy ⟨√k • z, mem_ball_zero_iff.2 hzM, ?_⟩
      have h6 : D.S.c + D.𝓒.A D.x z = D.S.e y := by
        rw [hz, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
      have h7 := D.S.e.left_inv hys
      rw [← h6] at h7
      rw [LocalModel.T, inv_smul_smul₀ hq.ne', D.T_eq, ← D.S_c, ← D.S_e]
      exact h7
    rw [h3, norm_zero, zero_pow two_ne_zero, zero_mul]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
private theorem ball_subset_r₀ {M : ℝ} {k : ℕ} {R : ℝ} (h : D.Scale M k R) :
    ball (0 : Cn n) (M / √k) ⊆ ball 0 D.𝓜.r₀ := by
  refine ball_subset_ball ?_
  rw [div_le_iff₀ (sqrt_pos h)]
  linarith [h.r₀, h.one_le]

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [BorelSpace X] in
private theorem measurableSet_image_T {M : ℝ} {k : ℕ} {R : ℝ} (h : D.Scale M k R) :
    MeasurableSet (D.𝓜.T D.x k '' ball 0 M) := by
  have hq := sqrt_pos h
  have h2 : (fun w : Cn n ↦ (√k)⁻¹ • w) '' ball 0 M = ball 0 (M / √k) := by
    rw [image_smul, _root_.smul_ball (inv_ne_zero hq.ne'), smul_zero, norm_inv,
      Real.norm_of_nonneg hq.le, inv_mul_eq_div]
  have himg : D.𝓜.T D.x k '' ball 0 M = D.𝓜.T₀ D.x '' ball 0 (M / √k) := by
    rw [← h2, image_image]
    rfl
  rw [himg]
  exact (D.𝓜.volume_image D.x rfl _ (ball_subset_r₀ h) measurableSet_ball).1

omit [IsManifold 𝓘(ℝ, Cn n) ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The integral over the ball in the coordinates of the model. -/
private theorem setIntegral_T₀_le [IsFiniteMeasure V] {M : ℝ} {k : ℕ} {R : ℝ}
    (h : D.Scale M k R) {Φ : X → ℝ}
    (hΦ : Continuous Φ) (hΦ0 : ∀ y, 0 ≤ Φ y) :
    IntegrableOn (fun w ↦ Φ (D.𝓜.T₀ D.x ((√k)⁻¹ • w))) (ball (0 : Cn n) M) ∧
      ∫ w in ball (0 : Cn n) M, Φ (D.𝓜.T₀ D.x ((√k)⁻¹ • w)) ≤
        (k : ℝ) ^ n * (D.𝓜.C * ∫ y, Φ y ∂V) := by
  have hq := sqrt_pos h
  have hkn : (0 : ℝ) < (k : ℝ) ^ n := pow_pos (by exact_mod_cast h.k_pos) n
  have hT₀ := D.𝓜.continuousOn_T₀ (x := D.x) rfl
  have hM := h.one_le
  have hscale : ∀ w ∈ closedBall (0 : Cn n) M, (√k)⁻¹ • w ∈ ball (0 : Cn n) D.𝓜.r₀ := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hq.le,
      inv_mul_lt_iff₀ hq, mul_comm]
    linarith [h.r₀]
  have hcont : ContinuousOn (fun w ↦ Φ (D.𝓜.T₀ D.x ((√k)⁻¹ • w))) (closedBall (0 : Cn n) M) :=
    hΦ.comp_continuousOn (hT₀.comp (continuous_const_smul _).continuousOn hscale)
  refine ⟨(hcont.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall,
    ?_⟩
  have h1 : ∫ w in ball (0 : Cn n) M, Φ (D.𝓜.T₀ D.x ((√k)⁻¹ • w)) =
      (k : ℝ) ^ n * ∫ z in ball (0 : Cn n) (M / √k), Φ (D.𝓜.T₀ D.x z) := by
    have h2 := setIntegral_ball_comp_sqrt (n := n) hq (M / √k)
      (fun w ↦ Φ (D.𝓜.T₀ D.x ((√k)⁻¹ • w)))
    simp only [inv_smul_smul₀ hq.ne', mul_div_cancel₀ M hq.ne'] at h2
    rw [h2, mul_inv_cancel_left₀ hkn.ne']
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ hkn.le
  refine D.𝓜.setIntegral_comp_le (x := D.x) rfl isOpen_ball (ball_subset_r₀ h) hΦ hΦ0 ?_
  have hc : ContinuousOn (fun z ↦ Φ (D.𝓜.T₀ D.x z)) (closedBall (0 : Cn n) (M / √k)) := by
    refine hΦ.comp_continuousOn (hT₀.mono (closedBall_subset_ball ?_))
    rw [div_lt_iff₀ hq]
    linarith [h.r₀]
  exact (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

omit [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The section obtained from the two-step correction approximates `f`. -/
private theorem isApprox_of_err [IsFiniteMeasure V] {M : ℝ} {k k' : ℕ} {R mσ Bσ ε : ℝ}
    (h : D.Scale M k R) (hr : D.Radius R mσ) (hσ : σ ∈ ((L.pow N).tensor A.dual).sections)
    (hB : ∀ y, ‖((L.pow N).tensor A.dual).val σ y‖ ^ 2 ≤ Bσ) (hkk : k' + N * D.S.m₀ = k)
    {f : Cn n → ℂ} (hf : DifferentiableOn ℂ f (ball 0 (2 * M)))
    {s' : (D.S.E k').ι → X → ℂ} (hs' : s' ∈ (D.S.E k').sections) {t : (L.pow k).ι → X → ℂ}
    (ht : t ∈ (L.pow k).sections)
    (htf : ∀ (l : L.ι) (a : A.ι), ∀ y ∈ L.U l ∩ A.U a,
      t l y = s' (l, a) y * σ (l, a) y ^ D.S.m₀)
    (hε : (Real.exp D.𝓒.C * D.𝓜.C + 1) * Bσ ^ D.S.m₀ * (k : ℝ) ^ n *
      ∫ y, D.errSq M k k' f s' y ∂V ≤ ε) :
    D.𝓜.IsApprox D.x k M (cutoff M) f ((L.pow k).val t) ε := by
  have hM : 0 < M := one_pos.trans_le h.one_le
  have hsm := isSmooth_ext h hr hσ hf k'
  set Φ := D.errSq M k k' f s' with hΦ
  have hΦc : Continuous Φ := continuous_errSq hsm hs'
  have hΦ0 : ∀ y, 0 ≤ Φ y := fun y ↦ sq_nonneg _
  have hBσ0 : 0 ≤ Bσ := (sq_nonneg _).trans (hB D.x)
  have h𝓜C : 0 ≤ D.𝓜.C := zero_le_one.trans D.𝓜.one_le_C
  have hkn : (0 : ℝ) ≤ (k : ℝ) ^ n := pow_nonneg (Nat.cast_nonneg _) n
  have hfin : ∀ c, c ≤ Real.exp D.𝓒.C * D.𝓜.C + 1 →
      c * Bσ ^ D.S.m₀ * (k : ℝ) ^ n * ∫ y, Φ y ∂V ≤ ε := fun c hc ↦ by
    refine le_trans ?_ hε
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (pow_nonneg hBσ0 _)) hkn) (integral_nonneg hΦ0)
  constructor
  · obtain ⟨hci, hle⟩ := setIntegral_T₀_le h hΦc hΦ0
    refine (integral_mono_of_nonneg (Eventually.of_forall fun w ↦ by positivity)
      (hci.const_mul _) (ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦
        loc_sub_le h hr hσ hB hkk hf hs' ht htf hw)).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hle (mul_nonneg (Real.exp_nonneg _)
      (pow_nonneg hBσ0 _))).trans (le_trans (le_of_eq ?_)
      (hfin _ (le_add_of_nonneg_right zero_le_one)))
    ring
  · have hout : ∀ y ∈ (D.𝓜.T D.x k '' ball 0 M)ᶜ,
        ‖(L.pow k).val t y‖ ^ 2 ≤ Bσ ^ D.S.m₀ * Φ y := by
      intro y hy
      have h2 : Φ y = ‖(D.S.E k').val s' y‖ ^ 2 := by
        rw [hΦ, errSq, val_sub, val_ext_eq_zero hM h (contDiff_G h hr hσ hf).2 hy,
          zero_sub, norm_neg]
      obtain ⟨l, hl⟩ := L.exists_mem_U y
      obtain ⟨a, ha⟩ := A.exists_mem_U y
      rw [norm_sq_val_mul_pow L A hkk (l := l) (a := a) ⟨hl, ha⟩ hs'.2.1 hσ.2.1 ht.2.1
        (htf l a y ⟨hl, ha⟩), h2, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) (hB y) _) (sq_nonneg _)
    have hi : ∀ u : X → ℝ, Continuous u → Integrable u V := fun u hu ↦
      hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace u)
    have htc : Continuous fun y ↦ ‖(L.pow k).val t y‖ ^ 2 :=
      continuous_norm_sq_val _ (fun i ↦ (ht.1 i).continuousOn) ht.2.1
    have h1 : ∫ y in (D.𝓜.T D.x k '' ball 0 M)ᶜ, ‖(L.pow k).val t y‖ ^ 2 ∂V ≤
        Bσ ^ D.S.m₀ * ∫ y, Φ y ∂V := by
      refine (setIntegral_mono_on (hi _ htc).integrableOn ((hi _ hΦc).const_mul _).integrableOn
        (measurableSet_image_T h).compl hout).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (hi _ hΦc)
        (Eventually.of_forall hΦ0)) (pow_nonneg hBσ0 _)
    refine (mul_le_mul_of_nonneg_left h1 hkn).trans (le_trans (le_of_eq ?_)
      (hfin 1 (le_add_of_nonneg_left (mul_nonneg (Real.exp_nonneg _) h𝓜C))))
    ring

omit [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- The error of the two-step correction, applied to `G`. -/
private theorem exists_correction [IsFiniteMeasure V] {R mσ Cχ : ℝ} (hr : D.Radius R mσ)
    (hσ : σ ∈ ((L.pow N).tensor A.dual).sections) (hCχ : 0 < Cχ)
    (hχ : ∀ (M : ℝ), 0 < M → ∀ w : Cn n, ‖fderiv ℝ (cutoff M) w‖ ≤ Cχ / M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℝ) (k k' : ℕ), D.Scale M k R → k' + N * D.S.m₀ = k → 1 ≤ k' →
      k ≤ 2 * k' → ∀ f : Cn n → ℂ, DifferentiableOn ℂ f (ball 0 (2 * M)) →
      0 < (∫ w in ball (0 : Cn n) M, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) →
      ∃ s' ∈ (D.S.E k').sections, (k : ℝ) ^ n * ∫ y, D.errSq M k k' f s' y ∂V ≤
        C / M ^ 2 * ∫ w in ball (0 : Cn n) M, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2) := by
  obtain ⟨C₂, hC₂, hstep⟩ := D.S.exists_two_step
  have hmσ := hr.mσ_pos
  set K₁ : ℝ := D.𝓒.C ^ (2 * n) * D.𝓒.C ^ 2 * Cχ ^ 2 * Real.exp D.𝓒.C / mσ ^ D.S.m₀ with hK₁
  have hC := D.𝓒.one_le_C
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨2 * C₂ * (K₁ + 1), by positivity, fun M k k' h hkk hk'1 hk'2 f hf hIpos ↦ ?_⟩
  set I : ℝ := ∫ w in ball (0 : Cn n) M, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2) with hI
  have hM : 0 < M := one_pos.trans_le h.one_le
  have hk0 : (0 : ℝ) < k := by exact_mod_cast h.k_pos
  have hk'0 : (0 : ℝ) < k' := by exact_mod_cast hk'1
  have hkn : (0 : ℝ) < (k : ℝ) ^ n := pow_pos hk0 n
  obtain ⟨hGc, hGs⟩ := contDiff_G h hr hσ hf
  set ε : ℝ := k * I / (M ^ 2 * k ^ n) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨s', hs', hbound⟩ := hstep k' hk'1 (D.G M k f) hGc hGs ε hε0
  refine ⟨s', hs', ?_⟩
  have hI2 : ∫ y, D.errSq M k k' f s' y ∂V ≤
      C₂ * (K₁ + 1) * (k * I / (k' * M ^ 2 * k ^ n)) := by
    have h1 := energy_G_le h hr hσ hf hCχ.le (fun w ↦ hχ M hM w) hkk
    rw [← hI, ← hK₁] at h1
    refine hbound.trans ((mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl)
      (div_nonneg hC₂ hk'0.le)).trans_eq ?_)
    rw [hε]
    field_simp
  refine (mul_le_mul_of_nonneg_left hI2 hkn.le).trans ?_
  have h2 : (k : ℝ) / k' ≤ 2 := by
    rw [div_le_iff₀ hk'0]
    exact_mod_cast hk'2
  have h3 : (k : ℝ) ^ n * (C₂ * (K₁ + 1) * (k * I / (k' * M ^ 2 * k ^ n))) =
      C₂ * (K₁ + 1) * (I / M ^ 2) * (k / k') := by
    field_simp
  rw [h3]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
  ring

omit [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Cn n) X] in
/-- **Lemma 16** for the local model. -/
theorem hasApprox [IsFiniteMeasure V] (D : SemiData L A V N σ)
    (hσ : σ ∈ ((L.pow N).tensor A.dual).sections) : D.𝓜.HasApprox := by
  obtain ⟨R, mσ, hr⟩ := exists_radius (D := D) hσ
  obtain ⟨Cχ, hCχ, hχ⟩ := exists_fderiv_cutoff_le n
  obtain ⟨C, -, hcorr⟩ := exists_correction hr hσ hCχ hχ
  have hFc : Continuous fun y ↦ ‖((L.pow N).tensor A.dual).val σ y‖ ^ 2 :=
    continuous_norm_sq_val _ (fun i ↦ (hσ.1 i).continuousOn) hσ.2.1
  obtain ⟨Bσ, hB⟩ : ∃ B : ℝ, ∀ y, ‖((L.pow N).tensor A.dual).val σ y‖ ^ 2 ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hFc.continuousOn
    exact ⟨B, fun y ↦ (le_abs_self _).trans (hB y (mem_univ y))⟩
  have hBσ0 : 0 ≤ Bσ := (sq_nonneg _).trans (hB D.x)
  set K : ℝ := (Real.exp D.𝓒.C * D.𝓜.C + 1) * Bσ ^ D.S.m₀ with hK
  have h𝓜C : 0 ≤ D.𝓜.C := zero_le_one.trans D.𝓜.one_le_C
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max Cχ (K * C + 1), lt_max_of_lt_left hCχ, fun M hM ↦ ?_⟩
  have hM0 : 0 < M := one_pos.trans_le hM
  obtain ⟨k₀, hk₀1, hk₀⟩ := eventually_scale hr hM
  refine ⟨k₀, hk₀1, fun k hk ↦ ?_⟩
  obtain ⟨h, hkN⟩ := hk₀ k hk
  refine ⟨h.r₀, cutoff M, (contDiff_cutoff M).continuous,
    fun w ↦ ⟨cutoff_nonneg M w, cutoff_le_one M w⟩, fun w hw ↦ cutoff_eq_one hM0 hw,
    fun w hw ↦ cutoff_eq_zero hM0 hw, fun w w' ↦ ?_, fun x hx f hf ↦ ?_⟩
  · refine (abs_cutoff_sub_le (fun z ↦ hχ M hM0 z) w w').trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) hM0.le)
      dist_nonneg
  rw [mem_singleton_iff.1 hx]
  set I : ℝ := ∫ w in ball (0 : Cn n) M, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun w ↦ by positivity
  have hCI : 0 ≤ max Cχ (K * C + 1) / M ^ 2 * I :=
    mul_nonneg (div_nonneg (hCχ.le.trans (le_max_left _ _)) (sq_nonneg _)) hI0
  rcases hI0.eq_or_lt with hI00 | hIpos
  · exact ⟨_, ⟨0, zero_mem _, rfl⟩, isApprox_zero hM0 hf hI00.symm k hCI⟩
  have h2N : 2 * N * D.S.m₀ = 2 * (N * D.S.m₀) := mul_assoc _ _ _
  set k' := k - N * D.S.m₀
  have hkk : k' + N * D.S.m₀ = k := by omega
  obtain ⟨s', hs', hbound⟩ := hcorr M k k' h hkk (by omega) (by omega) f hf hIpos
  obtain ⟨t, ht, htf⟩ := exists_mul_pow_section L A hkk hσ hs'
  refine ⟨_, ⟨t, ht, rfl⟩, isApprox_of_err h hr hσ hB hkk hf hs' ht htf ?_⟩
  rw [← hK, mul_assoc]
  refine (mul_le_mul_of_nonneg_left hbound hK0).trans ?_
  rw [← hI, ← mul_assoc, mul_div_assoc']
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)) (sq_nonneg _)) hI0

end SemiData

end FM
