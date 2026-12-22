/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeManifolds.Fock.OneVariable
public import FeketeManifolds.Abstract.Levels
public import FeketeManifolds.Model.Bergman
import FeketeManifolds.Model.OneDim.Sampling
import FeketeManifolds.Model.OneDim.Interpolation

/-!
# Dimension one: the density conditions are sufficient (Sections 9.2 and 9.3)

The conditions (47) and (52), and the sufficiency parts of Theorems 8 and 9, for section systems
with isotropic normal coordinates.

## Implementation notes

* The conditions are read in scaled normal coordinates in `OneDim.Density`.
* Sampling: by contradiction, sup-sampling at the levels in `[k, (1 + ε) k]` (`OneDim.Sampling`,
  with `eq_zero_of_dense`), then Proposition 1.
* Interpolation (p. 460): `OneDim.Lagrange` and `OneDim.Interpolation`, then Proposition 2. The
  radius `r / a x` of the discs depends on the point, so `exists_lagrange_of_sparse` is used with
  finitely many radii. The bound at the other points of `Λ k` is `O(1 / M)` for each of them, so the
  sums of Proposition 2 are `O(1 / M)`, not `O(M ^ (-1 / 2))`. The peaking factor uses the same
  level `e` twice; the integrals in (iv) are estimated by the identity
  `∫ |Π_e(x, y)|² dV(y) = Π_e(x, x)`.
-/

public section

open MeasureTheory Metric Set Filter Module
open scoped ComplexConjugate ENNReal Topology

namespace FM

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Measure X} [IsFiniteMeasure V] [V.IsOpenPosMeasure] {S : SectionSystem X}
  {β : X → ℝ}
  {P : Set X}
  {ν : Measure X} {a : X → ℝ}

/-- The sufficiency part of Theorem 8. -/
theorem LocalModel.isSamplingArray_of_density (𝓜 : LocalModel S V 1 univ)
    (hS : S.IsRegular V 1) (hP : S.IsPositive V 1 β) (hiso : 𝓜.IsIsotropic a)
    (hβ : ∀ x, β x = 1 / (Real.pi ^ 1 * 𝓜.D x))
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity 1)) {Λ : ℕ → Finset X}
    (hΛ : IsSeparatedArray Λ) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {k₀ : ℕ}
    (h : ∀ k ≥ k₀, ∀ x, criticalDensity 1 + ε <
      ((Λ k : Set X) ∩ ball x (r / √k)).ncard / (k * ν.real (ball x (r / √k)))) :
    S.IsSamplingArray V 1 Λ := by
  obtain ⟨c, hc, hd⟩ := 𝓜.exists_dense_coord hP hiso hβ hν hε hr h
  obtain ⟨ε₁, C, hε₁, hC, k₁, hk₁, hsup⟩ := 𝓜.exists_sup_sampling_of_dense hiso hΛ hc hr hd
  obtain ⟨δ, hδ, hsep⟩ := hΛ
  obtain ⟨A, B, hA, hB, d₀, hd₀, hsam⟩ :=
    isSamplingFor_of_sup hS hP (lt_min hδ one_pos) (min_le_right δ 1)
  set e := min ε₁ 1
  have he0 : 0 < e := lt_min hε₁ one_pos
  refine ⟨max k₁ (⌈2 * (d₀ + 1) / e⌉₊), A, B * C ^ 2 * (2 / e) ^ (2 * 1), hA, by positivity,
    fun k hk ↦ ?_⟩
  have hkk₁ : k₁ ≤ k := (le_max_left _ _).trans hk
  have hk1 : 1 ≤ k := hk₁.trans hkk₁
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hek : 2 * ((d₀ : ℝ) + 1) ≤ e * k := by
    rw [mul_comm e, ← div_le_iff₀ he0]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hk)
  set d := ⌊e * k⌋₊
  have hdle : (d : ℝ) ≤ e * k := Nat.floor_le (by positivity)
  have hdlt : e * k < d + 1 := Nat.lt_floor_add_one _
  have hd₀d : d₀ ≤ d := Nat.le_floor (by linarith)
  have hdk : d ≤ k := by
    have : e * k ≤ k := mul_le_of_le_one_left hk0.le (min_le_right _ _)
    exact_mod_cast hdle.trans this
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd₀.trans hd₀d
  have hsep' : IsSeparatedAt (min δ 1) k (Λ k) := fun x hx y hy hxy ↦
    le_trans (by gcongr; exact min_le_left _ _) (hsep k hk1 x hx y hy hxy)
  have hle : ((k + d : ℕ) : ℝ) ≤ (1 + ε₁) * k := by
    have := mul_le_mul_of_nonneg_right (min_le_left ε₁ 1) hk0.le
    push_cast
    linarith
  have h1 := hsam d hd₀d k hdk (Λ k) hsep' C
    fun s hs m hm hsm x ↦ hsup k hkk₁ (k + d) (Nat.le_add_right _ _) hle s hs m hm hsm x
  have hratio : (k : ℝ) / d ≤ 2 / e := by
    rw [div_le_div_iff₀ hd0 he0]
    have : (0 : ℝ) ≤ d₀ := Nat.cast_nonneg _
    linarith
  intro s hs
  refine ⟨(h1 s hs).1, (h1 s hs).2.trans ?_⟩
  gcongr

/-- The sufficiency part of Theorem 9. -/
theorem LocalModel.isInterpolationArray_of_density (𝓜 : LocalModel S V 1 univ)
    (hV : VolumeBounds V 2) (hS : S.IsRegular V 1) (hP : S.IsPositive V 1 β) (hM : 𝓜.HasApprox)
    (hiso : 𝓜.IsIsotropic a) (hβ : ∀ x, β x = 1 / (Real.pi ^ 1 * 𝓜.D x))
    (hν : ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity 1)) {Λ : ℕ → Finset X}
    (hΛ : IsSeparatedArray Λ) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {k₀ : ℕ}
    (h : ∀ k ≥ k₀, ∀ x, ((Λ k : Set X) ∩ ball x (r / √k)).ncard / (k * ν.real (ball x (r / √k))) <
      criticalDensity 1 - ε) :
    S.IsInterpolationArray V 1 Λ := by
  obtain ⟨c, hc, hc1, hsp⟩ := 𝓜.exists_sparse_coord hP hiso hβ hν hε hr h
  exact 𝓜.isInterpolationArray_of_sparse hV hS hP hM hiso hΛ hc hc1 hr hsp

end FM
