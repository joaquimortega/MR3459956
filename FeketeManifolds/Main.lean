/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Abstract.Invariance
public import FeketeManifolds.Abstract.Wasserstein
public import FeketeManifolds.Geometry.Big
public import FeketeManifolds.Geometry.Isotropic
public import FeketeManifolds.Model.OneDim
public import FeketeManifolds.Model.Simultaneous
public import FeketeManifolds.Model.Strict

/-!
# The main theorems

`X` is a compact complex manifold of dimension `n ≥ 1`, with a smooth Riemannian metric, its
Riemannian distance and its volume `V`. It is connected because the distance is finite. The paper
takes a hermitian metric; only the theorems of dimension one use that the metric is hermitian. The
real manifold structure is a consequence of the complex one, but Lean needs both instances to speak
about Riemannian metrics.
-/

public section

open MeasureTheory Metric Set Filter Module Bundle
open scoped ContDiff ENNReal Topology Manifold

namespace FM

section Translation

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X]
  [ChartedSpace (Cn n) X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [MeasurableSpace X]
  {V : Measure X} {L : HermitianLineBundle n X}

private lemma isSamplingArray_iff (Λ : ℕ → Finset X) :
    L.IsSamplingArray V Λ ↔ L.system.IsSamplingArray V n Λ := by
  simp only [HermitianLineBundle.IsSamplingArray, SectionSystem.IsSamplingArray,
    L.isSamplingSet_iff]
  rfl

private lemma isInterpolationArray_iff (Λ : ℕ → Finset X) :
    L.IsInterpolationArray V Λ ↔ L.system.IsInterpolationArray V n Λ := by
  simp only [HermitianLineBundle.IsInterpolationArray, SectionSystem.IsInterpolationArray,
    L.isInterpolationSet_iff]
  rfl

omit [MeasurableSpace X] in
private lemma isFeketeSet_of_isFekete {k : ℕ} {F : Finset X} (hF : (L.pow k).IsFekete F) :
    IsFeketeSet (L.system.H k) F :=
  ((L.pow k).isFekete_iff F).1 hF

omit [MeasurableSpace X] in
private lemma finrank_system (k : ℕ) :
    finrank ℂ (L.system.H k) = finrank ℂ (L.pow k).sections := by
  have hinj : Function.Injective ((L.pow k).valₗ.domRestrict (L.pow k).sections) := fun s t h ↦
    Subtype.ext ((L.pow k).injOn_val s.property t.property h)
  exact ((LinearEquiv.ofInjective _ hinj).trans
    (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict _ _))).finrank_eq.symm

end Translation

section CurvatureMeasure

variable {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X]
  [BorelSpace X] {V ν : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure]
  {S : SectionSystem X} {n : ℕ} {β : X → ℝ}

omit [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] [IsFiniteMeasure V]
  [V.IsOpenPosMeasure] in
private lemma criticalDensity_pos (n : ℕ) : 0 < criticalDensity n := by
  unfold criticalDensity
  positivity

omit [Nonempty X] [V.IsOpenPosMeasure] in
private lemma isFiniteMeasure_curvature (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n)) :
    IsFiniteMeasure ν := by
  rw [hν]
  exact isFiniteMeasure_withDensity_ofReal
    ((hP.continuous.div_const _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).hasFiniteIntegral

omit [CompactSpace X] [Nonempty X] [IsFiniteMeasure V] in
private lemma isOpenPosMeasure_curvature (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n)) :
    ν.IsOpenPosMeasure := by
  have hac : V ≪ ν := by
    rw [hν]
    refine withDensity_absolutelyContinuous'
      (hP.continuous.div_const _).measurable.ennreal_ofReal.aemeasurable (ae_of_all _ fun x ↦ ?_)
    exact (ENNReal.ofReal_pos.2 (div_pos (hP.pos x) (criticalDensity_pos n))).ne'
  exact hac.isOpenPosMeasure

omit [Nonempty X] in
private lemma measureReal_ball_pos (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n)) (x : X) {r : ℝ}
    (hr : 0 < r) : 0 < ν.real (ball x r) := by
  have := isFiniteMeasure_curvature hP hν
  have := isOpenPosMeasure_curvature hP hν
  exact ENNReal.toReal_pos (measure_ball_pos ν x hr).ne' (measure_ne_top _ _)

omit [Nonempty X] in
/-- The ratio (2) as a real number. -/
private lemma densityRatio_eq_ofReal (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n))
    (Λ : ℕ → Finset X) {k : ℕ} (hk : 1 ≤ k) (x : X) {r : ℝ} (hr : 0 < r) :
    densityRatio n ν Λ k x r = ENNReal.ofReal
      (((Λ k : Set X) ∩ ball x r).ncard / ((k : ℝ) ^ n * ν.real (ball x r))) := by
  have := isFiniteMeasure_curvature hP hν
  have hb := measureReal_ball_pos hP hν x hr
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hfin : ((Λ k : Set X) ∩ ball x r).Finite := (Λ k).finite_toSet.inter_of_left _
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow hk0.le, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ofReal_measureReal, densityRatio, ← hfin.cast_ncard_eq]
  rfl

/-- The lower bound of Theorem 2, for sets with the cardinality of the Fekete points. -/
private lemma wasserstein_lower (hn : 1 ≤ n) (hV : VolumeBounds V (2 * n))
    (hP : S.IsPositive V n β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n)) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ F : Finset X, F.card = finrank ℂ (S.H k) →
      ENNReal.ofReal (c / √k) ≤ wasserstein (pointMeasure F) ((ν univ)⁻¹ • ν) := by
  have := isFiniteMeasure_curvature hP hν
  have := isOpenPosMeasure_curvature hP hν
  have : NeZero ν := ⟨Measure.measure_univ_pos.1 (isOpen_univ.measure_pos ν univ_nonempty)⟩
  set m := ν.real univ with hm
  have hm0 : 0 < m := ENNReal.toReal_pos (isOpen_univ.measure_pos ν univ_nonempty).ne'
    (measure_ne_top _ _)
  set a := criticalDensity n * m with ha
  have ha0 : 0 < a := mul_pos (criticalDensity_pos n) hm0
  have hprob : (ν univ)⁻¹ • ν =
      V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n / m) := by
    have h1 : (ν univ)⁻¹ = ENNReal.ofReal m⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hm0, hm, ofReal_measureReal]
    rw [h1]
    conv_lhs => arg 2; rw [hν]
    rw [← withDensity_smul _
      (hP.continuous.div_const _).measurable.ennreal_ofReal]
    congr 1
    funext x
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.2 hm0.le), inv_mul_eq_div]
  obtain ⟨C, hC, k₁, hk₁, hN⟩ := abs_finrank_sub_le hP hν
  have : IsProbabilityMeasure ((ν univ)⁻¹ • ν) := isProbabilityMeasureSMul
  obtain ⟨c, hc, h⟩ := le_wasserstein hn hV
    ((hP.continuous.div_const (criticalDensity n)).div_const m) hprob (a + C)
  refine ⟨c, hc, max k₁ (⌈(2 * C / a) ^ 2⌉₊), fun k hk F hF ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₁.trans ((le_max_left _ _).trans hk)
  have : (0 : ℝ) < k := by exact_mod_cast hk1
  have hsq : 1 ≤ √(k : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hk1)
  have hsmall : 2 * C / a ≤ √(k : ℝ) := by
    refine Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans ?_)
    exact_mod_cast (le_max_right _ _).trans hk
  have hK : (0 : ℝ) < (k : ℝ) ^ n := by positivity
  have hb := hN k ((le_max_left _ _).trans hk)
  rw [show criticalDensity n * (k : ℝ) ^ n * ν.real univ = a * (k : ℝ) ^ n by
    rw [ha, hm]; ring] at hb
  have herr : C * (k : ℝ) ^ n / √k ≤ C * (k : ℝ) ^ n :=
    div_le_self (by positivity) hsq
  have herr' : C * (k : ℝ) ^ n / √k ≤ a / 2 * (k : ℝ) ^ n := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ ha0] at hsmall
    nlinarith
  obtain ⟨hlow, hup⟩ := abs_le.1 hb
  have hNpos : (0 : ℝ) < finrank ℂ (S.H k) := by
    nlinarith [mul_pos ha0 hK]
  refine h k hk1 F (Finset.card_pos.1 ?_) ?_
  · rw [hF]
    exact_mod_cast hNpos
  · rw [hF]
    linarith

omit [Nonempty X] in
/-- The condition (47) of Theorem 8 follows from `D⁻(Λ) > criticalDensity`. -/
private lemma exists_lower_condition [Nontrivial X] (hP : S.IsPositive V 1 β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity 1)) {Λ : ℕ → Finset X}
    (h : ENNReal.ofReal (criticalDensity 1) < lowerDensity 1 ν Λ) :
    ∃ (ε r : ℝ) (k₀ : ℕ), 0 < ε ∧ 0 < r ∧ ∀ k ≥ k₀, ∀ x, criticalDensity 1 + ε <
      ((Λ k : Set X) ∩ ball x (r / √k)).ncard / (k * ν.real (ball x (r / √k))) := by
  have hD : 0 < diam (univ : Set X) :=
    diam_pos nontrivial_univ isCompact_univ.isBounded
  obtain ⟨q, -, hcq, hqD⟩ := ENNReal.lt_iff_exists_real_btwn.1 h
  have hcq' := (ENNReal.ofReal_lt_ofReal_iff'.1 hcq).1
  obtain ⟨R, hR, hR0⟩ := ((eventually_lt_of_lt_liminf hqD).and (eventually_gt_atTop 0)).exists
  set D := diam (univ : Set X)
  refine ⟨(q - criticalDensity 1) / 2, R, max 1 ⌈(R / D) ^ 2⌉₊, by linarith, hR0,
    fun k hk x ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
  have : (0 : ℝ) < k := by exact_mod_cast hk1
  have hsq : 0 < √(k : ℝ) := by positivity
  have hRD : R / √k ≤ D := by
    have h1 : R / D ≤ √(k : ℝ) := by
      refine Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans ?_)
      exact_mod_cast (le_max_right _ _).trans hk
    rw [div_le_iff₀ hD] at h1
    rw [div_le_iff₀ hsq]
    linarith
  have h2 : lowerCount 1 ν Λ R ≤ densityRatio 1 ν Λ k x (R / √k) :=
    iInf_le_of_le x (iInf_le_of_le k (iInf_le_of_le (R / √k)
      (iInf_le_of_le hk1 (iInf_le_of_le le_rfl (iInf_le _ hRD)))))
  have h3 := hR.trans_le h2
  rw [densityRatio_eq_ofReal hP hν Λ hk1 x (div_pos hR0 hsq), pow_one] at h3
  have := (ENNReal.ofReal_lt_ofReal_iff'.1 h3).1
  linarith

omit [Nonempty X] in
/-- The condition (52) of Theorem 9 follows from `D⁺(Λ) < criticalDensity`. -/
private lemma exists_upper_condition [Nontrivial X] (hP : S.IsPositive V 1 β)
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity 1)) {Λ : ℕ → Finset X}
    (h : upperDensity 1 ν Λ < ENNReal.ofReal (criticalDensity 1)) :
    ∃ (ε r : ℝ) (k₀ : ℕ), 0 < ε ∧ 0 < r ∧ ∀ k ≥ k₀, ∀ x,
      ((Λ k : Set X) ∩ ball x (r / √k)).ncard / (k * ν.real (ball x (r / √k))) <
        criticalDensity 1 - ε := by
  have hD : 0 < diam (univ : Set X) :=
    diam_pos nontrivial_univ isCompact_univ.isBounded
  obtain ⟨q, -, hDq, hqc⟩ := ENNReal.lt_iff_exists_real_btwn.1 h
  have hqc' := (ENNReal.ofReal_lt_ofReal_iff'.1 hqc).1
  obtain ⟨R, hR, hR0⟩ := ((eventually_lt_of_limsup_lt hDq).and (eventually_gt_atTop 0)).exists
  set D := diam (univ : Set X)
  refine ⟨(criticalDensity 1 - q) / 2, R, max 1 ⌈(R / D) ^ 2⌉₊, by linarith, hR0,
    fun k hk x ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
  have : (0 : ℝ) < k := by exact_mod_cast hk1
  have hsq : 0 < √(k : ℝ) := by positivity
  have hRD : R / √k ≤ D := by
    have h1 : R / D ≤ √(k : ℝ) := by
      refine Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans ?_)
      exact_mod_cast (le_max_right _ _).trans hk
    rw [div_le_iff₀ hD] at h1
    rw [div_le_iff₀ hsq]
    linarith
  have h2 : densityRatio 1 ν Λ k x (R / √k) ≤ upperCount 1 ν Λ R :=
    le_iSup_of_le x (le_iSup_of_le k (le_iSup_of_le (R / √k)
      (le_iSup_of_le hk1 (le_iSup_of_le le_rfl (le_iSup
        (fun _ : R / √k ≤ D ↦ densityRatio 1 ν Λ k x (R / √k)) hRD)))))
  have h3 := h2.trans_lt hR
  rw [densityRatio_eq_ofReal hP hν Λ hk1 x (div_pos hR0 hsq), pow_one] at h3
  have := (ENNReal.ofReal_lt_ofReal_iff'.1 h3).1
  linarith

end CurvatureMeasure

/-- A compact manifold of positive dimension has two points. -/
private lemma nontrivial_of_chartedSpace {n : ℕ} (hn : 1 ≤ n) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (Cn n) X] [Nonempty X] : Nontrivial X := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set c := chartAt (Cn n) x
  have h1 : c.target ∈ 𝓝[≠] (c x) :=
    nhdsWithin_le_nhds (c.open_target.mem_nhds (mem_chart_target _ _))
  obtain ⟨z, hz, hne⟩ := Filter.nonempty_of_mem (inter_mem h1 self_mem_nhdsWithin)
  refine ⟨c.symm z, x, fun h ↦ hne ?_⟩
  rw [mem_singleton_iff, ← c.right_inv hz, h]

/-- `ρⁿ a` is close to `a` for `ρ = 1 ± t` with `t` small. -/
private lemma exists_pow_mul_close (n : ℕ) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1 + t) ^ n * a < a + ε ∧ a - ε < (1 - t) ^ n * a := by
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), (1 + t) ^ n * a < a + ε :=
    (Continuous.tendsto (by fun_prop) 0).eventually_lt_const (by simpa using hε)
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), a - ε < (1 - t) ^ n * a :=
    (Continuous.tendsto (by fun_prop) 0).eventually_const_lt (by simpa using hε)
  have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1 := eventually_lt_nhds one_pos
  have h := (h1.and (h2.and h3)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨t, ⟨ha, hb, hc⟩, ht⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨t, ht, hc, ha, hb⟩

/-- A lower density only depends on the sets of the large levels. -/
private lemma lowerDensity_congr {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    (n : ℕ) (ν : Measure X) {Λ Λ' : ℕ → Finset X} {k₀ : ℕ} (h : ∀ k ≥ k₀, Λ k = Λ' k) :
    lowerDensity n ν Λ = lowerDensity n ν Λ' := by
  refine liminf_congr ?_
  filter_upwards [eventually_gt_atTop (diam (univ : Set X) * √k₀)]
    with R hR
  refine iInf_congr fun x ↦ iInf_congr fun k ↦ iInf_congr fun r ↦ iInf_congr fun hk ↦
    iInf_congr fun hRr ↦ iInf_congr fun hrD ↦ ?_
  have hsq : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hk₀ : k₀ ≤ k := by
    by_contra hlt
    have h1 : R ≤ diam (univ : Set X) * √k := (div_le_iff₀ hsq).1 (hRr.trans hrD)
    have h2 : √(k : ℝ) ≤ √k₀ := Real.sqrt_le_sqrt (by exact_mod_cast (not_le.1 hlt).le)
    exact (hR.trans_le (h1.trans (mul_le_mul_of_nonneg_left h2 diam_nonneg))).false
  simp only [densityRatio, h k hk₀]

namespace Main

variable {n : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [ChartedSpace (Cn n) X] [IsManifold 𝓘(ℂ, Cn n) ∞ X] [IsManifold 𝓘(ℝ, Cn n) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn n) ∞ (Cn n) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn n) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn n) X] [MeasurableSpace X] [BorelSpace X]
  {V ν : Measure X} {L : HermitianLineBundle n X}

omit [Nonempty X] in
/-- **Theorem 1** (p. 426). The ball has radius `r ≥ 1 / √k`: for a fixed `r > 0` this holds for all
large `k`. The constant depends neither on `r` nor on `x`. -/
theorem theorem1 (hn : 1 ≤ n) (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) :
    ∃ (C : ℝ) (k₀ : ℕ), ∀ k ≥ k₀, ∀ F : Finset X, (L.pow k).IsFekete F → ∀ x : X, ∀ r : ℝ,
      1 / √k ≤ r → |(((F : Set X) ∩ ball x r).ncard : ℝ) / F.card -
        ν.real (ball x r) / ν.real univ| ≤ C / (r * √k) * (ν.real (ball x r) / ν.real univ) := by
  have := hV.isFiniteMeasure
  have := hV.isOpenPosMeasure
  have hVB := hV.volumeBounds hn
  have hS := L.isRegular hV
  obtain ⟨𝓜, -, hPk, -, hD⟩ := hL.exists_localModel hV
  have hP := 𝓜.isPositive hPk (hL.kernel_decay hV)
  have hν' := hD ν hν
  obtain ⟨C, -, k₀, -, h⟩ := fekete_equidistribution hn hVB hS hP hν'
  exact ⟨C, k₀, fun k hk F hF ↦ h k hk F (isFeketeSet_of_isFekete hF)⟩

/-- **Theorem 2** (p. 426). -/
theorem theorem2 (hn : 1 ≤ n) (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) :
    ∃ (c C : ℝ) (k₀ : ℕ), 0 < c ∧ ∀ k ≥ k₀, ∀ F : Finset X, (L.pow k).IsFekete F →
      ENNReal.ofReal (c / √k) ≤ wasserstein (pointMeasure F) ((ν univ)⁻¹ • ν) ∧
        wasserstein (pointMeasure F) ((ν univ)⁻¹ • ν) ≤ ENNReal.ofReal (C / √k) := by
  have := hV.isFiniteMeasure
  have := hV.isOpenPosMeasure
  have hVB := hV.volumeBounds hn
  obtain ⟨𝓜, -, hPk, -, hD⟩ := hL.exists_localModel hV
  have hP := 𝓜.isPositive hPk (hL.kernel_decay hV)
  have hν' := hD ν hν
  obtain ⟨c, hc, k₁, hlow⟩ := wasserstein_lower hn hVB hP hν'
  obtain ⟨C, -, k₂, -, hup⟩ := wasserstein_le hVB hP hν'
  refine ⟨c, C, max k₁ k₂, hc, fun k hk F hF ↦ ?_⟩
  have hF' := isFeketeSet_of_isFekete hF
  exact ⟨hlow k ((le_max_left _ _).trans hk) F hF'.card_eq,
    hup k ((le_max_right _ _).trans hk) F hF'⟩

/-- The remark after Theorem 2: the lower bound holds for all sets with the cardinality of the
Fekete points. -/
theorem theorem2_lower (hn : 1 ≤ n) (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) :
    ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧ ∀ k ≥ k₀, ∀ F : Finset X,
      F.card = finrank ℂ (L.pow k).sections →
        ENNReal.ofReal (c / √k) ≤ wasserstein (pointMeasure F) ((ν univ)⁻¹ • ν) := by
  have := hV.isFiniteMeasure
  have := hV.isOpenPosMeasure
  have hVB := hV.volumeBounds hn
  obtain ⟨𝓜, -, hPk, -, hD⟩ := hL.exists_localModel hV
  have hP := 𝓜.isPositive hPk (hL.kernel_decay hV)
  have hν' := hD ν hν
  obtain ⟨c, hc, k₀, h⟩ := wasserstein_lower hn hVB hP hν'
  exact ⟨c, k₀, hc, fun k hk F hF ↦ h k hk F (hF.trans (finrank_system k).symm)⟩

omit [Nonempty X] in
/-- **Theorem 3 (i)** (p. 428). -/
theorem theorem3_sampling (hn : 1 ≤ n) (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ)
    (h : L.IsSamplingArray V Λ) :
    ∃ M R₀ : ℝ, ∀ R ≥ R₀, ENNReal.ofReal (criticalDensity n - M / R) ≤ lowerCount n ν Λ R := by
  have := hV.isFiniteMeasure
  have := hV.isOpenPosMeasure
  have hVB := hV.volumeBounds hn
  have hS := L.isRegular hV
  obtain ⟨𝓜, -, hPk, -, hD⟩ := hL.exists_localModel hV
  have hP := 𝓜.isPositive hPk (hL.kernel_decay hV)
  have hν' := hD ν hν
  obtain ⟨M, R₀, -, h'⟩ := le_lowerCount hn hVB hS hP hν' hΛ ((isSamplingArray_iff Λ).1 h)
  exact ⟨M, R₀, h'⟩

omit [Nonempty X] in
/-- **Theorem 3 (ii)** (p. 428). -/
theorem theorem3_interpolation (hn : 1 ≤ n) (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ)
    (h : L.IsInterpolationArray V Λ) :
    ∃ M R₀ : ℝ, ∀ R ≥ R₀, upperCount n ν Λ R ≤ ENNReal.ofReal (criticalDensity n + M / R) := by
  have := hV.isFiniteMeasure
  have := hV.isOpenPosMeasure
  have hVB := hV.volumeBounds hn
  have hS := L.isRegular hV
  obtain ⟨𝓜, -, hPk, -, hD⟩ := hL.exists_localModel hV
  have hP := 𝓜.isPositive hPk (hL.kernel_decay hV)
  have hν' := hD ν hν
  obtain ⟨M, R₀, -, h'⟩ :=
    upperCount_le hn hVB hS hP hν' hΛ ((isInterpolationArray_iff Λ).1 h)
  exact ⟨M, R₀, h'⟩

omit [Nonempty X] in
/-- **Corollary 1** (p. 428), sampling arrays, with the strict inequality that the paper proves only
in dimension one. -/
theorem corollary1_sampling (hn : 1 ≤ n) (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ)
    (h : L.IsSamplingArray V Λ) :
    ENNReal.ofReal (criticalDensity n) < lowerDensity n ν Λ := by
  have := hV.isFiniteMeasure
  have := hV.isOpenPosMeasure
  have hVB := hV.volumeBounds hn
  have hS := L.isRegular hV
  obtain ⟨𝓜, hA, hPk, -, hD⟩ := hL.exists_localModel hV
  have hP := 𝓜.isPositive hPk (hL.kernel_decay hV)
  have hν' := hD ν hν
  exact 𝓜.lt_lowerDensity hn hVB hS hP hA hν' hΛ ((isSamplingArray_iff Λ).1 h)

omit [Nonempty X] in
/-- **Corollary 1** (p. 428), interpolation arrays, with the strict inequality that the paper proves
only in dimension one. -/
theorem corollary1_interpolation (hn : 1 ≤ n) (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ)
    (h : L.IsInterpolationArray V Λ) :
    upperDensity n ν Λ < ENNReal.ofReal (criticalDensity n) := by
  have := hV.isFiniteMeasure
  have := hV.isOpenPosMeasure
  have hVB := hV.volumeBounds hn
  have hS := L.isRegular hV
  obtain ⟨𝓜, -, hPk, -, hD⟩ := hL.exists_localModel hV
  have hP := 𝓜.isPositive hPk (hL.kernel_decay hV)
  have hν' := hD ν hν
  exact 𝓜.upperDensity_lt hn hVB hS hP hPk hν' hΛ ((isInterpolationArray_iff Λ).1 h)

omit [Nonempty X] in
/-- **Corollary 2** (p. 435). -/
theorem corollary2 (hn : 1 ≤ n) (hV : IsVolume n V) (hL : L.IsPositive) {F : ℕ → Finset X}
    (hF : ∀ k, (L.pow k).IsFekete (F k)) {ε : ℝ} (hε : 0 < ε) :
    L.IsSamplingArray V (fun k ↦ F ⌊(1 + ε) * k⌋₊) ∧
      (ε < 1 → L.IsInterpolationArray V fun k ↦ F ⌊(1 - ε) * k⌋₊) := by
  have := hV.isFiniteMeasure
  have := hV.isOpenPosMeasure
  have hS := L.isRegular hV
  obtain ⟨𝓜, -, hPk, -, -⟩ := hL.exists_localModel hV
  have hP := 𝓜.isPositive hPk (hL.kernel_decay hV)
  rw [isSamplingArray_iff, isInterpolationArray_iff]
  exact fekete_arrays hS hP (fun k ↦ isFeketeSet_of_isFekete (hF k)) hε

/-- **Corollary 3** (p. 448). -/
theorem corollary3 (hn : 1 ≤ n) (hV : IsVolume n V) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) {ε : ℝ} (hε : 0 < ε) :
    (∃ Λ : ℕ → Finset X, IsSeparatedArray Λ ∧ L.IsSamplingArray V Λ ∧
      upperDensity n ν Λ < ENNReal.ofReal (criticalDensity n + ε)) ∧
    ∃ Λ : ℕ → Finset X, IsSeparatedArray Λ ∧ L.IsInterpolationArray V Λ ∧
      ENNReal.ofReal (criticalDensity n - ε) < lowerDensity n ν Λ := by
  have := hV.isFiniteMeasure
  have := hV.isOpenPosMeasure
  have hVB := hV.volumeBounds hn
  have hS := L.isRegular hV
  obtain ⟨𝓜, -, hPk, -, hD⟩ := hL.exists_localModel hV
  have hP := 𝓜.isPositive hPk (hL.kernel_decay hV)
  have hν' := hD ν hν
  choose F hF using fun k ↦ exists_isFeketeSet (L.system.isSectionSpace k)
  obtain ⟨δ, hδ, -, hsep⟩ := hS.exists_isSeparatedAt
  obtain ⟨t, ht, ht1, hup, hlow⟩ := exists_pow_mul_close n (criticalDensity n) hε
  have h1t : 0 < 1 - t := by linarith
  have hcrit : 0 < criticalDensity n := criticalDensity_pos n
  have harr := fekete_arrays hS hP hF ht
  constructor
  · refine ⟨fun k ↦ F ⌊(1 + t) * k⌋₊, ⟨δ / 2, by positivity, fun k hk a ha b hb hab ↦ ?_⟩,
      (isSamplingArray_iff _).2 harr.1, ?_⟩
    · have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      have hm : k ≤ ⌊(1 + t) * k⌋₊ := Nat.le_floor (by nlinarith)
      have hm2 : (⌊(1 + t) * k⌋₊ : ℝ) ≤ 2 ^ 2 * k :=
        (Nat.floor_le (by positivity)).trans (by nlinarith)
      have hsq : √(⌊(1 + t) * k⌋₊ : ℝ) ≤ 2 * √k := by
        refine (Real.sqrt_le_sqrt hm2).trans_eq ?_
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
      refine le_trans ?_ (hsep _ (hk.trans hm) _ (hF _) a ha b hb hab)
      rw [div_div]
      exact div_le_div_of_nonneg_left hδ.le
        (Real.sqrt_pos.2 (by exact_mod_cast hk.trans hm)) hsq
    · rw [(density_fekete hn hVB hS hP hν' (by positivity : (0 : ℝ) < 1 + t) hF).2]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hup
  · set k₀ := ⌈(1 - t)⁻¹⌉₊
    set Λ : ℕ → Finset X := fun k ↦ if k < k₀ then ∅ else F ⌊(1 - t) * k⌋₊ with hΛ
    have hΛF : ∀ k ≥ k₀, Λ k = F ⌊(1 - t) * k⌋₊ := fun k hk ↦ ite_eq_right (not_lt.2 hk)
    refine ⟨Λ, ⟨δ, hδ, fun k hk a ha b hb hab ↦ ?_⟩, (isInterpolationArray_iff _).2 ?_, ?_⟩
    · have hkk : ¬k < k₀ := fun h ↦ by simp [hΛ, h] at ha
      rw [hΛF k (not_lt.1 hkk)] at ha hb
      have : (0 : ℝ) < k := by exact_mod_cast hk
      have hm : 1 ≤ ⌊(1 - t) * k⌋₊ := by
        refine Nat.le_floor ?_
        have h1 : (1 - t)⁻¹ ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast not_lt.1 hkk)
        rw [Nat.cast_one]
        exact (inv_le_iff_one_le_mul₀' h1t).1 h1
      have hmk : (⌊(1 - t) * k⌋₊ : ℝ) ≤ k :=
        (Nat.floor_le (by positivity)).trans (by nlinarith)
      refine le_trans ?_ (hsep _ hm _ (hF _) a ha b hb hab)
      exact div_le_div_of_nonneg_left hδ.le (Real.sqrt_pos.2 (by exact_mod_cast hm))
        (Real.sqrt_le_sqrt hmk)
    · obtain ⟨k₁, C, hC, h⟩ := harr.2 ht1
      refine ⟨max k₀ k₁, C, hC, fun k hk ↦ ?_⟩
      rw [hΛF k ((le_max_left _ _).trans hk)]
      exact h k ((le_max_right _ _).trans hk)
    · rw [lowerDensity_congr n ν hΛF,
        (density_fekete hn hVB hS hP hν' h1t hF).1]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hlow

omit [Nonempty X] in
/-- **Theorem 5** (p. 429). The manifold is projective: this is expressed by the existence of a
positive line bundle `A` (Kodaira). -/
theorem theorem5 (hn : 1 ≤ n) (hV : IsVolume n V) {A : HermitianLineBundle n X}
    (hA : A.IsPositive) (hL : L.IsSemipositive) {x₀ : X} (hx : L.IsPositiveAt x₀)
    (Λ : ℕ → Finset X) : ¬(L.IsSamplingArray V Λ ∧ L.IsInterpolationArray V Λ) := by
  have := hV.isFiniteMeasure
  have := hV.isOpenPosMeasure
  obtain ⟨N, -, hσ⟩ := exists_section_pow_tensor_dual hn hV hA hL hx
  obtain ⟨x, 𝓜, hM⟩ := hL.exists_localModel hV hA hx hσ
  rw [isSamplingArray_iff, isInterpolationArray_iff]
  exact 𝓜.not_sampling_and_interpolation (singleton_nonempty x) hn (L.isRegular hV) hM Λ

end Main

namespace Main

variable {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [ChartedSpace (Cn 1) X] [IsManifold 𝓘(ℂ, Cn 1) ∞ X] [IsManifold 𝓘(ℝ, Cn 1) ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Cn 1) ∞ (Cn 1) (fun x : X ↦ TangentSpace 𝓘(ℝ, Cn 1) x)]
  [IsRiemannianManifold 𝓘(ℝ, Cn 1) X] [MeasurableSpace X] [BorelSpace X]
  {V ν : Measure X} {L : HermitianLineBundle 1 X}

/-- **Theorem 8** (p. 456): sampling arrays and the condition (47). The densities are with respect
to `k (i∂∂̄φ)`, and the critical value is `1 / (2π)`. -/
theorem theorem8 (hV : IsVolume 1 V) (hH : IsHermitianMetric 1 X) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ) :
    L.IsSamplingArray V Λ ↔ ∃ (ε r : ℝ) (k₀ : ℕ), 0 < ε ∧ 0 < r ∧ ∀ k ≥ k₀, ∀ x,
      criticalDensity 1 + ε <
        ((Λ k : Set X) ∩ ball x (r / √k)).ncard / (k * ν.real (ball x (r / √k))) := by
  have := hV.isFiniteMeasure
  have := hV.isOpenPosMeasure
  have := nontrivial_of_chartedSpace le_rfl X
  have hS := L.isRegular hV
  obtain ⟨𝓜, hA, hPk, hT, hD⟩ := hL.exists_localModel hV
  have hP := 𝓜.isPositive hPk (hL.kernel_decay hV)
  have hν' := hD ν hν
  constructor
  · intro h
    exact exists_lower_condition hP hν' (𝓜.lt_lowerDensity le_rfl (hV.volumeBounds le_rfl) hS hP
      hA hν' hΛ ((isSamplingArray_iff Λ).1 h))
  · rintro ⟨ε, r, k₀, hε, hr, h⟩
    obtain ⟨a, hiso⟩ := 𝓜.exists_isIsotropic hV hH hT
    exact (isSamplingArray_iff Λ).2
      (𝓜.isSamplingArray_of_density hS hP hiso (fun _ ↦ rfl) hν' hΛ hε hr h)

/-- **Theorem 9** (p. 459): interpolation arrays and the condition (52). -/
theorem theorem9 (hV : IsVolume 1 V) (hH : IsHermitianMetric 1 X) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ) :
    L.IsInterpolationArray V Λ ↔ ∃ (ε r : ℝ) (k₀ : ℕ), 0 < ε ∧ 0 < r ∧ ∀ k ≥ k₀, ∀ x,
      ((Λ k : Set X) ∩ ball x (r / √k)).ncard / (k * ν.real (ball x (r / √k))) <
        criticalDensity 1 - ε := by
  have := hV.isFiniteMeasure
  have := hV.isOpenPosMeasure
  have := nontrivial_of_chartedSpace le_rfl X
  have hS := L.isRegular hV
  obtain ⟨𝓜, hA, hPk, hT, hD⟩ := hL.exists_localModel hV
  have hP := 𝓜.isPositive hPk (hL.kernel_decay hV)
  have hν' := hD ν hν
  constructor
  · intro h
    exact exists_upper_condition hP hν' (𝓜.upperDensity_lt le_rfl (hV.volumeBounds le_rfl) hS hP
      hPk hν' hΛ ((isInterpolationArray_iff Λ).1 h))
  · rintro ⟨ε, r, k₀, hε, hr, h⟩
    obtain ⟨a, hiso⟩ := 𝓜.exists_isIsotropic hV hH hT
    exact (isInterpolationArray_iff Λ).2 (𝓜.isInterpolationArray_of_density
      (hV.volumeBounds le_rfl) hS hP hA hiso (fun _ ↦ rfl) hν' hΛ hε hr h)

/-- **Theorem 4** (p. 428), sampling arrays. -/
theorem theorem4_sampling (hV : IsVolume 1 V) (hH : IsHermitianMetric 1 X) (hL : L.IsPositive)
    (hν : L.IsCurvatureMeasure ν) {Λ : ℕ → Finset X} (hΛ : IsSeparatedArray Λ) :
    L.IsSamplingArray V Λ ↔ ENNReal.ofReal (criticalDensity 1) < lowerDensity 1 ν Λ := by
  refine ⟨corollary1_sampling le_rfl hV hL hν hΛ, fun h ↦ (theorem8 hV hH hL hν hΛ).2 ?_⟩
  have := hV.isFiniteMeasure
  have := hV.isOpenPosMeasure
  have := nontrivial_of_chartedSpace le_rfl X
  obtain ⟨𝓜, -, hPk, -, hD⟩ := hL.exists_localModel hV
  exact exists_lower_condition (𝓜.isPositive hPk (hL.kernel_decay hV)) (hD ν hν) h

/-- **Theorem 4** (p. 428), interpolation arrays. -/
theorem theorem4_interpolation (hV : IsVolume 1 V) (hH : IsHermitianMetric 1 X)
    (hL : L.IsPositive) (hν : L.IsCurvatureMeasure ν) {Λ : ℕ → Finset X}
    (hΛ : IsSeparatedArray Λ) :
    L.IsInterpolationArray V Λ ↔ upperDensity 1 ν Λ < ENNReal.ofReal (criticalDensity 1) := by
  refine ⟨corollary1_interpolation le_rfl hV hL hν hΛ,
    fun h ↦ (theorem9 hV hH hL hν hΛ).2 ?_⟩
  have := hV.isFiniteMeasure
  have := hV.isOpenPosMeasure
  have := nontrivial_of_chartedSpace le_rfl X
  obtain ⟨𝓜, -, hPk, -, hD⟩ := hL.exists_localModel hV
  exact exists_upper_condition (𝓜.isPositive hPk (hL.kernel_decay hV)) (hD ν hν) h

end Main

end FM
