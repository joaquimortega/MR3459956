# Review rv3: `Fock/*`, `Model/*`, `Main.lean`, `C_fock_model.md`

Independent referee. State reviewed: the working tree of 22 Dec, 20:56 (after the fixes of rv1 and rv2). Read: the PDF (Sections 1, 4, 6–9), `Defs.lean`, `Abstract/*`, `Geometry/*`, `Dbar/Local`, `FH.exists_extension` and its definitions, `AnalysisToolkit…JensenZeros`.
Checked in Lean:
* `scratch/rv3_approx.lean`: `rv3_not_hasApprox`, a complete proof (standard axioms only) that the **old** `HasApprox` (bound with `ball 0 (2 * M)`) was contradictory for all `n ≥ 1`, `P ≠ ∅`. It was compiled against the old definition and does not apply to the new one.
* `scratch/rv3_weak.lean`: `TendstoWeakly.eventually_exists` without the hypothesis `hΓ` (complete proof).
* `Model/Defs`, `Model/Strict`, `Abstract/Levels` and `Main` elaborate after the changes.

Everything else is checked by hand.

## Verdicts
| File | Statements | Written proof |
|---|---|---|
| Fock/Defs | correct, faithful | – |
| Fock/Basic | true; two unused hypotheses (4) | correct |
| Fock/Uniqueness | true | correct and complete |
| Fock/OneVariable | true; unused hypotheses (4) | correct |
| Model/Defs | correct **after** the change of `HasApprox` | – |
| Model/Limits | true; `hB`, `hC` superfluous (5) | correct |
| Model/Simultaneous | true | correct |
| Model/Bergman | true | (34) correct; universality has a gap (3) |
| Model/Strict | true; `Nonempty` superfluous (5) | correct |
| Model/OneDim | true; `Nonempty` superfluous (5) | sampling correct; interpolation has two gaps (2) |
| Main | faithful; all theorems follow from the other files | assembly not written: see below (6) |
| NOTEBOOK, Sections 8–9 | entries 5, 6, 7 and those of 8 are right | additions (7) |

**No open blocker in these files.** Three majors: one outside my files (1), two gaps in the proof document (2, 3).

## Major
**1. `Dbar/Local.lean`, `exists_holomorphic_near`: true, but it says nothing** (not in my part; same kind of error as `HasApprox`; rv2 marks it as correct).
The conclusion is `∃ h, DifferentiableOn ℂ h (ball c (2ρ)) ∧ ∫ z in ball c (2ρ), ‖g z - h z‖² e^{-ψ z} ≤ …`. For `n ≥ 1`, `h(z) = (z₁ - c₁ - 2ρ)^{-(n+1)}` is holomorphic on the open ball and not square integrable (`rv3_nonint`, up to a translation and a dilation); `g` is bounded and `e^{-ψ}` is bounded below there, so the integrand is not integrable, the Bochner integral is `0`, and the statement holds for this `h` and any `g`. A user cannot conclude that `h` is close to `g`: B5 (step 1), B9 (i), (iii) cannot use it.
Fix: B0 constructs an entire function (`h = θg - u_R`, `∂̄h = 0` on `ℂⁿ`), so change one line:
```lean
    ∃ h : Cn n → ℂ, Differentiable ℂ h ∧
      ∫ z in ball c (2 * ρ), ‖g z - h z‖ ^ 2 * Real.exp (-ψ z) ≤
        K⁻¹ * (∫ z in ball c (3 * ρ), ‖conjWirtingerDeriv g z‖ ^ 2 * Real.exp (-ψ z) + ε) := by
```
Then `g`, `h`, `ψ` are continuous on `closedBall c (2ρ)` and the integral is a true one. (`exists_section_near` has no such problem: `g` and `s` are continuous on the compact `X`.)

**2. D3, interpolation: two gaps in the use of `exists_lagrange_of_sparse`.** The Lean statements are true.
 * *The radius is not fixed.* The constant of `exists_lagrange_of_sparse` depends on `r`, and it is applied with the radius `r/a(λ)`, which depends on `λ`, `k`. Nothing says that the constants are bounded. Add: "`a₁≤a≤a₂` by `J_mem`. Let `q<1` with `(1-c)/q²≤1-c/2` and `ρ_i=q^i r/a₁`, `i≤I`, `ρ_I<r/a₂`. Given `r'=r/a(λ)` take `i` with `qr'≤ρ_i≤r'`: `#(Γ∩ball z ρ_i)≤#(Γ∩ball z r')≤(1-c)r'²≤(1-c/2)ρ_i²`. Use the largest of the finitely many constants `C(δ',ρ_i,c/2)`."
 * *The discs with centre in `M<|z|<2M`.* With `Γ=pull∩ball 0 (2M)` and the density known only for `|z|≤M`, the sentence "near the boundary there are fewer points, so it holds for all `z`" is not correct. Take `Γ=pull λ k' Λ_k∩ball 0 M` and `k₀(M)` such that the density in coordinates holds for `|z|≤M+r/a₁`; for larger `|z|` the disc contains no point of `Γ`. The points with `|σ|≥M` do not need `f(σ)=0`, because `χ(σ)=0` and `(loc s-χ(σ)f)(σ)=loc s(σ)`. If `B(σ,δ')` crosses `|w|=M`, there `|loc s-χf|=|loc s|` outside `ball 0 M`, controlled by the second part of `IsApprox`.
 * To write also: `Λ_k` is only `δ√(k'/k)`-separated at the level `k'<k`.

**3. C6, `kernel_universality`: the last step is not justified.** "`G(w,w')-e^{⟨w',w⟩}` is holomorphic in `(w,conj w')` and vanishes on the diagonal, so it is zero" is a statement on a totally real subspace of `ℂ²ⁿ`, with normal families in `2n` variables of functions that are antiholomorphic in `w'`; no lemma of `Fock/Basic` gives it. It reduces to one variable. Replace by:
 "By contradiction: `x_j`, `k_j→∞`, `w_j→w`, `w'_j→w'` (ultrafilter). Put `a_j=(w_j+w'_j)/2`, `b_j=(w_j-w'_j)/(2i)` and `g_j(t)=G_j(a_j+t b_j, a_j+conj(t) b_j)`, `t∈ℂ`. `g_j` is holomorphic (`G_j(u,u')=c∑_m loc s_m(u) conj(loc s_m(u'))`), locally bounded by `|K(x,y)|²≤K(x,x)K(y,y)` and (34), so `g_j→g` entire (`exists_tendsto_of_locally_bounded`, `n=1`). For real `t` both arguments agree and `g(t)=e^{|a+tb|²}`, by (34) and the uniform continuity of `D`. So `g(t)=exp(inner ℂ (a+conj(t) b) (a+t b))` for all `t` (identity theorem in `ℂ`). For `t=i` the arguments are `w_j` and `w'_j`: `G_j(w_j,w'_j)→exp(inner ℂ w' w)`."

## Minor
**4. Unused hypotheses** (the policy of rv1 and rv2 applied to `Fock/*`).
 * `TendstoWeakly.eventually_exists`: drop `hΓ` (checked in Lean). If no point of `Γ i` is in the ball, the sum is `0` without any finiteness.
```lean
theorem TendstoWeakly.eventually_exists {ι : Type*} {l : Filter ι} {δ : ℝ} (hδ : 0 < δ)
    {Γ : ι → Set (Cn n)} {Γ₀ : Set (Cn n)} (h0 : IsSep δ Γ₀)
    (h : TendstoWeakly Γ l Γ₀) {σ : Cn n} (hσ : σ ∈ Γ₀) {ε : ℝ} (hε : 0 < ε) :
```
 * `TendstoWeakly.eventually_forall`: drop `h0`. The test function vanishes on `Γ₀`, so its sum is `0`; `hΓ`, `hδ` are needed. In the proof treat `Γ₀=∅` apart (`infDist` to the empty set is `0`): use the cut-off alone.
```lean
theorem TendstoWeakly.eventually_forall {ι : Type*} {l : Filter ι} {δ : ℝ} (hδ : 0 < δ)
    {Γ : ι → Set (Cn n)} {Γ₀ : Set (Cn n)} (hΓ : ∀ᶠ i in l, IsSep δ (Γ i))
    (h : TendstoWeakly Γ l Γ₀) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
```
 * `eq_zero_of_dense`: `δ`, `hδ`, `hs` are not needed. If `f ≠ 0` its zeros are discrete, so `Γ` is finite in discs, and Jensen needs no more.
```lean
theorem eq_zero_of_dense {Γ : Set (Cn 1)} {r c : ℝ} (hr : 0 < r)
    (hc : 0 < c) (hd : ∀ z, ENNReal.ofReal ((1 + c) * r ^ 2) ≤ (Γ ∩ closedBall z r).encard)
```
**5. Superfluous, for consistency with the changes in `Abstract/*`.**
 * `isFockSampling_of_tendstoWeakly`: `(hB : 0 < B)`; `isFockInterpolation_of_tendstoWeakly`: `(hC : 0 < C)`. Replace the constant by `max 1 B`, `max 1 C` in the proof. Delete them.
 * `[Nonempty X]` in `lt_lowerDensity`, `upperDensity_lt`, `isSamplingArray_of_density`, `isInterpolationArray_of_density`: for `X=∅` the densities are `⊤` and `0`, and all arrays are sampling and interpolating. Delete it. (`0 < M` in `exists_lagrange_of_dual` can stay.)
 * In `Main.lean` only `theorem2` and `theorem2_lower` need `[Nonempty X]` (for `X=∅` the distance is `0`). Harmless; the implementers will be asked for `omit`.
**6. The assembly of `Main` is one line of the README.** Add the section "Assembly of `Main`" below to the documents. The only facts not stated anywhere are `diam X > 0` and the passage between `densityRatio` and the real quotient; suggested as private lemmas in `Main.lean`.
**7. NOTEBOOK, additions (Section 9), checked against the PDF.**
 * p. 460, construction of `g_λ`: "`g_λ(z)=0` if `d>2C/√k`, `g_λ(z)=1` if `d<C/√k`" should be `χ_{λ,k}`; the equation is `∂̄u=-∂̄χ…`; `‖u‖²≤ε` should be `≤ε/k`; and `k⁻¹∑|g_λ(λ')|²≤ε` should be `∑_{λ'≠λ}|g_λ(λ')|²≤ε`, because with the factor `k⁻¹` (ii) and (iii) of Proposition 2 do not follow.
 * p. 463: "`Σ∈W(Λ)` and so `D⁺(Λ)<1`" should be `D⁺(Σ)<1`. p. 457: `μ_k((x,(R+cr)/√k))` lacks the `B`.
 * Entries 5 (p. 453), 6 (pp. 458, 462, 463), 7 (p. 462) and, in 8, Definition 4 and Section 9.1: correct.
**8. D2.** "(up to the boundary of the ball)" can be deleted: `|w|<r₀√k ⇔ |√(k'/k)w|<r₀√k'`, so `pull x k Λ=√(k/k')·pull x k' Λ` exactly.
**9. D4.** After the removal of `hm`, `m=0` is allowed and "`hball` excludes a point" is false for `m=0`. Then `X` is finite and for `k` large the balls are points and hypothesis and conclusion are the same inequality with `ε/2≤ε`: one line. Also a line of `Invariance.lean` has lost its line break (`(hb : 0 < b)    (hVν …`).
**10. Corollary 3.** The paper's densities are used for separated arrays. The arrays of the proof are separated; `IsSeparatedArray Λ ∧` could be added to both parts (`exists_isSeparatedAt` at the level `⌊(1±ε)k⌋`; for the finitely many `k` where this level is `0` the set has at most one point, since the sections of the trivial bundle on a connected `X` are constant). Optional.

## Assembly of `Main` (each theorem follows)
Common: `haveI := hV.isFiniteMeasure`, `hV.isOpenPosMeasure`; `S := L.system`, `hS := L.isRegular hV`, `hVB := hV.volumeBounds hn`; `⟨𝓜, hA, hPk, hT, hD⟩ := hL.exists_localModel hV`; `β x := 1/(πⁿ 𝓜.D x)`; `hP := 𝓜.isPositive hPk (hL.kernel_decay hV)`; `hν' := hD ν hν` has literally the form `ν = V.withDensity fun x ↦ ENNReal.ofReal (β x / criticalDensity n)`. `isFekete_iff`, `isSamplingSet_iff`, `isInterpolationSet_iff` for `L.pow k` translate the definitions (`S.H k` is by definition `(L.pow k).sections.map (L.pow k).valₗ`).
 * **Thm 1**: `fekete_equidistribution`. **Thm 3**: `le_lowerCount`, `upperCount_le`. **Cor 1**: `𝓜.lt_lowerDensity` (`hA`), `𝓜.upperDensity_lt` (`hPk`). **Cor 2**: `fekete_arrays`.
 * **Thm 2**: `wasserstein_le`; lower bound: `card_eq`, `abs_finrank_sub_le` (`0<N_k≤Dkⁿ` for `k` large) and `le_wasserstein` for `(ν univ)⁻¹•ν = V.withDensity (ofReal (β/(crit·ν.real univ)))`, a probability with continuous density.
 * **Cor 3**: `exists_isFeketeSet` for all `k`, `fekete_arrays`, `density_fekete` with `ρ=1±ε'`, `(1+ε')ⁿcrit<crit+ε`, `(1-ε')ⁿcrit>crit-ε`, `ε'<1` (also when `ε≥crit`, since `ρⁿcrit>0`).
 * **Thm 5**: `exists_section_pow_tensor_dual`, `IsSemipositive.exists_localModel` (some `x`, `P={x}`), `not_sampling_and_interpolation`.
 * **Thm 8, 9 (⇐)**: `LocalModel.exists_isIsotropic hV hH 𝓜 hT`, then `isSamplingArray_of_density`, `isInterpolationArray_of_density` with `hβ := fun _ ↦ rfl`.
 * **Thm 8 (⇒), Thm 4 (⇐, sampling)**: from `crit<D⁻`: choose real `q` with `crit<q<D⁻`; then `q<lowerCount R` for some `R>0`; put `r=R`, `k₀≥max(1,(R/diam X)²)`, `ε=(q-crit)/2`: this is (47). Thm 8 (⇒) starts from Cor 1; Thm 4 (⇐) ends with Thm 8 (⇐); Thm 4 (⇒) is Cor 1. The same for Thm 9 with `D⁺<q<crit`.
 * Needed there: `0<diam X` (if `diam X=0`, `X={x}=ball x r` for all `r>0`, so `0<V X≤C r^{2n}→0`), and `densityRatio 1 ν Λ k x r = ofReal (ncard/(k ν.real (ball x r)))` for `k≥1`, `r>0` (`0<ν(ball)<⊤` because `β/crit` is continuous and positive).

## Points checked without objection
* **Conjugations.** `inner ℂ w z=∑conj(w_j)z_j`: `fock_reproducing` is right (`∫w·conj(w)e^{-|w|²}=π` for `f(w)=w`, `n=1`); `e^{⟨σ,z⟩-|σ|²/2}` is holomorphic in `z`; `fr w·K(Tw,Tw')·conj(fr w')→e^{⟨w',w⟩}` with `K(x,y)=∑s_j(x)conj s_j(y)`. The series in `IsFockInterpolation.eq_zero` converges absolutely (`Γ` is separated), so no junk value of `tsum`.
* **`IsFockSampling.eq_zero`.** `v-(ψ_R-ψ_R(σ))f=-g+ψ_R(σ)f` is holomorphic and equal to `v(σ)` at `σ`; `fockSum Γ g≤CR⁻²m(3R)` for `R≥1`; `FH.hormander` with `c=1`; the iteration gives `R^{2n+2N-2j}`; `m` is nondecreasing, so `m=0`.
* **Dual.** `πⁿ∑|b|²=∫g·conj(∑b_σk_σ)e^{-|z|²}`; Schur for `|σ|≤3R`; for `|σ|>3R`, `|z|<2R`, so `|z-σ|>R` and the tail is `CR^{2n}e^{-cR²}`; the iteration with the tail terms is right.
* **No simultaneous sequences**: `Γ=∅`; `(z-σ₀)₁g` has polynomial growth; `n≥1` is used only here.
* **Jensen**: `n(t)≥(1+c)(t-r)²`, against `R²/2`; critical value one point per area `π`. The lemma of the toolkit has the form needed (finite sets of zeros).
* **`exists_lagrange_of_sparse`** from `FH.exists_extension 1`, `m=M=½`, `ε=δ/2`, `p=2`: `ker dT=0`, so uniform flatness is separation `2ε`; `area T` is counting measure; `fockNorm φ 2` has the weight `e^{-|z|²}`; `leviMass(log|T|)=(π/2)#|v|²`, `leviMass φ=(π/2)r²|v|²`; `c>1` or `Γ=∅` are harmless. `Slices.lean` of MR2217685 has `leviMass_log_line` and `isHolomorphicOn_of_isSeparated` ready.
* **Weak limits.** `finsum` over `Γ i` has finite support for separated sets and compactly supported `f`; `pull` is finite (`T` is injective on the ball); level `0` gives `pull=∅`.
* **Normal coordinates.** `fr₀ᵏ` is the frame at the level `k`: with `|ε|≤C|z|³`, `kε=O(|w|³/√k)`. The two levels `k`, `k'` only change the dilation. `LocalModel` is achievable (enlarge `C`), and is not required to depend continuously on `x`; continuity of `D` follows from (34).
* **`HasApprox` (new)**: `f` is continuous on `closedBall 0 M`, so the bound is a true integral; this is what B8 proves; for `f∈BF²` it gives all that C4 and D3 use. `HasPeak`: the error `C/√k` is right with `ρ=k^{1/6}`. `IsIsotropic`: true for a hermitian metric in dimension one, with `J₀(0)=a²`.
* **`integral_image`** for arbitrary `g`: measurable embedding and `withDensity`; `R≤0` gives `0=0`.
* **Theorem 6** with moving centres and levels `κ i`: the constants are those of `𝓜`; in the sampling part the points outside are controlled by (10) and the second estimate of `IsApprox`.
* **`exists_sup_sampling`, `exists_dual_bound`**: `ε_j=1/j`, weak limits of the two dilations agree; `Λ_k=∅` is included (`Γ=∅` is not sampling); in the dual `m≥0` follows because `k'≥1`.
* **(47), (52)**: `k·crit·ν(ball(Tw,r/√k))→βDπ(r/a)²=(r/a)²`, so the critical density is `1/(2π)` with `ν=i∂∂̄φ`. `k=0` or `ν(ball)=0` make the quotient `0`: (47) is then false and (52) is `0<crit-ε`; harmless, since the theorems quantify over `k₀`.
* **Main**: `1/√k≤r` in Theorem 1; `R=0` or `R<0` never matters; Theorem 3 for `X` of small diameter; `⨅=⊤`, `⨆=0` only if `R/√k>diam X` for all `k`, that is `diam X=0`. The strict inequality of Corollary 1 for all `n` is proved by D2 and is correct. Theorem 5: `X` projective is expressed by a positive `A` (Kodaira), faithful.
