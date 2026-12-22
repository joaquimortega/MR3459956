# Layer A: the paper for section systems (`FeketeManifolds/Abstract/*`)

A section, written in a unit frame at each point, is a function `s : X → ℂ` with `‖s x‖ = |s(x)|`. `s` itself may be **non-measurable** (the frame is chosen); only products `s·conj t` (`s,t ∈ H k`) are continuous (`IsSectionSpace.continuous_mul_conj`).
So never integrate `s`; integrate `‖s‖²`, `s·conj t`, `‖s‖^p`, and products `(s conj t)(u conj v)`. `‖K(x,y)‖²=∑ᵢⱼ (bᵢ conj bⱼ)(x)·conj((bᵢ conj bⱼ)(y))` is continuous on `X×X`.
`X` is compact, so continuous functions are integrable. All proofs are those of the paper, Sections 2.2–7; `K_k` is `kernel V (S.H k)`.

## A1 `Kernel.lean` (Section 2.2, Lemmas 1, 2)
* `continuous_norm`: `‖s‖ = √(re (s conj s))`.
* `exists_isONB`: `ip` is a positive definite hermitian form on `H`: if `∫‖s‖²=0`, the continuous function `‖s‖²` vanishes (`Continuous.ae_eq_iff_eq`/`integral_eq_zero_iff_of_nonneg` + open positivity). Build an `InnerProductSpace.Core` on `H` (local instances), take `stdOrthonormalBasis`, reindex to `Fin (finrank ℂ H)`; or Gram–Schmidt. Mind that Mathlib's inner product is conjugate linear in the first variable: `⟪s,t⟫ = ip t s`.
* `kernel_eq_sum`: two ONB are related by a unitary matrix `U`; `∑ⱼ bⱼ(x)conj bⱼ(y)` is invariant. Alternatively: both sums have the reproducing property and lie in `H` in `x` and conj-`H` in `y`: `K(x,y)=∫ K(z,y) conj(K'(z,x))… = K'(x,y)`.
* `reproducing`: expand `s = ∑ cⱼ bⱼ`, `∫ s conj bⱼ = cⱼ`. (5), (6): from the sum. (7): `∫ |K(x,y)|²dV(y) = ∑ᵢⱼ bᵢ(x)conj bⱼ(x)∫ conj bᵢ bⱼ = ∑|bⱼ(x)|²`.
* `norm_sq_le_kernel`: Cauchy–Schwarz in coordinates `s(x)=∑cⱼbⱼ(x)`, `∑|cⱼ|²=‖s‖²`.
* `sum_le` (Lemma 2): apply `submean` at each `x∈Λ` with radius parameter `δ/2`: the balls `B(x,(δ/2)/√k)` are pairwise disjoint; `(√k/(δ/2))^(2n)=4ⁿkⁿ/δ^(2n)`; sum of integrals over disjoint balls ≤ ∫_X.

## A2 `Fekete.lean` (Section 3, Section 4)
* `exists_isFeketeSet`: `|det(bᵢ(xⱼ))|²=∑_{σ,τ}± ∏ⱼ b_{σj}(xⱼ)conj b_{τj}(xⱼ)` is continuous on `X^N`, compact and nonempty.
* `card_eq`: the determinant at the maximum is `≠0`: `H` has dimension `N` as a space of functions, so evaluation functionals span the dual and there are points with nonzero determinant (choose points inductively, or: `N` independent functionals among evaluations via `Submodule.span = ⊤`). So the `xⱼ` are distinct (equal columns give det 0), and `#F=N`.
* `exists_lagrange`: `ℓⱼ(x)=det(M with column j replaced by (bᵢ(x))ᵢ)/det M` (Cramer; `Matrix.updateCol`, `Matrix.det_updateCol…`), linear in the replaced column, so in `H`; `ℓⱼ(xᵢ)=δᵢⱼ`; `|ℓⱼ|≤1` by the extremal property. Expansion: `s` and `∑ s(xⱼ)ℓⱼ` agree at the `xⱼ`, and evaluation at the `xⱼ` is injective on `H` (det ≠ 0). No conjugates are needed: `l a a = 1`. (The paper's `⟨s(xⱼ),ℓⱼ(xⱼ)⟩` is `s a`.)
* Lemma 3: `ℓ_a` with `ℓ_a(a)=1`, `ℓ_a(b)=0`, `‖ℓ_a‖≤1`; `lipschitz` with `M=1`: `1 ≤ C√k d(a,b)`. `δ=min(1,1/C)`. (The paper argues by contradiction with the gradient estimate of Lemma 4; `lipschitz` is that estimate, see B2.)
* Lemma 6 (integers): `d=εk`, `m=⌊d/2⌋`, `m'=d-m`, both `≥k₀` if `d≥d₀=2k₀+1`, and `m,m' ≥ d/3`.
  Interpolation: `F` Fekete for `H(k-d)`; `Q_a(x)=ℓ_a(x)·K_m(x,a)K_{m'}(x,a)/(K_m(a,a)K_{m'}(a,a)) ∈ H k` (`mul_mem`, `k-d+m+m'=k`). `Q_a(b)=δ_{ab}`. By Cauchy–Schwarz, (7) and (8): `∫|Q_a| ≤ (K_m(a,a)K_{m'}(a,a))^{-1/2} ≲ d^{-n}` (19).
  (20): `∑_a|K_m(x,a)||K_{m'}(x,a)|` by Cauchy–Schwarz and Lemma 2 at level `m` for `y↦K_m(y,x)`, with `F` separated at level `k-d`, hence `δ√(m/k)`-separated at level `m` : `∑_a|K_m(x,a)|² ≲ mⁿ(k/m)ⁿδ^{-2n}K_m(x,x) ≲ kⁿmⁿ`. So `∑_a|Q_a(x)| ≲ (k/d)ⁿ`.
  `Q=∑v_aQ_a`; (22): `|Q|² ≤ (∑|v_a|²|Q_a|)(∑|Q_a|)`; integrate: `∫|Q|²≲ (k/d)ⁿ d^{-n}∑|v_a|² = k^{-n}(k/d)^{2n}∑|v_a|²`. ∎
  Sampling: left inequality: Lemma 2 at level `k`, `F` is `δ/√(k+d)≥(δ/√(1+D))/√k`-separated. Right: for fixed `x`, `P_x(y)=s(y)K_m(y,x)K_{m'}(y,x)/(K_m(x,x)K_{m'}(x,x))∈H(k+d)`; expand in the `ℓ_a` and evaluate at `y=x`: `|s(x)|≤∑_a|s(a)||Q_a(x)|`, `Q_a(x)=|K_m(a,x)K_{m'}(a,x)|/(K_m(x,x)K_{m'}(x,x))`; continue as before.

## A3 `Landau.lean` (Section 5)
* `exists_eigenbasis`: the hermitian matrix `(ip (V|Ω) bᵢ bⱼ)` in an ONB; `Matrix.IsHermitian.spectral_theorem`, `eigenvalues₀` are antitone; the new basis `∑U… ` is again an ONB. `λᵢ=∫_Ω|b'ᵢ|² ∈[0,1]`.
* (28), (29): `kernel_eq_sum` with the eigenbasis.
* Lemma 9: elementary inequalities `1_{(γ,1]}(x) ≥ x - x(1-x)/(1-γ)`, `≤ x + x(1-x)/γ`, and by (7) `∑λ-∑λ² = ∬_{Ω×Ωᶜ}|K|²`.
* Lemma 10: `N=#(Λ∩B(z,(r+δ/2)/√k))`. If `N ≥ dim H` trivial. Otherwise a nonzero `s` in the span of the first `N+1` eigensections vanishes on these points. Sampling and (10) with radius `(δ/2)/√k` (disjoint balls, contained in `Ωᶜ` if the centre is outside `B(z,(r+δ/2)/√k)`): `‖s‖² ≤ K₀B∫_{Ωᶜ}|s|²`. `λ_{N+1}‖s‖² ≤ ∑λⱼ|cⱼ|² = ∫_Ω|s|² ≤ (1-1/(K₀ max(1,B)))‖s‖²`; `γ = 1-1/(K max(1,B))` with `K=max(K₀,2)`. So `n(Ω,γ)≤N`. The points `z` of `B(x,…)` in the printed proof are misprints for `B(z,…)`.
* Lemma 11: `W`= orthogonal complement in `H` of the sections vanishing on `Λ`; for `s∈W`, `‖s‖²≤Ck^{-n}∑_Λ|s|²`: the interpolant of `s|_Λ` with estimate, projected to `W`, is `s`. For `x₁..x_N∈Λ∩B(z,(r-δ)/√k)` take `sⱼ∈W`, `sⱼ(xᵢ)=δᵢⱼ`, `0` on the rest of `Λ`; `F` their span, dimension `N`; for `s∈F`: `‖s‖²≤K₀C∫_Ω|s|²` (non-strict: the printed strict inequality fails for `s=0`). With `γ=1/(2K₀max(1,C))` (so that `>` holds for `s≠0`), min–max: if `λ_N≤γ`, `F` meets the span of the eigensections `N,…` nontrivially (dimension count), contradiction. If `r≤δ` the ball is empty.
* Lemmas 7, 8: combine with Lemma 9; increase `K` to absorb `1/(1-γ)`, `1/γ`. Integrals are nonnegative.

## A4 `Decay.lean` (Lemmas 12, 14)
By (9) `|K_k(x,y)|≤Ckⁿe^{-c√k d}`. The paper uses dyadic shells and integration by parts for a decreasing majorant. Discrete version of the same argument: for `x`, `∫_{d(x,y)≥A/√k}|K|^p ≤ ∑_{j≥0} (Ckⁿ)^p e^{-cp(A+j)}V(B(x,(A+j+1)/√k)) ≲ k^{n(p-1)}e^{-cA/2}`.
For `x∈Ω=B(z,r/√k)`, with `t=r-√k d(x,z)>0`, `Ωᶜ⊂{d(x,y)≥t/√k}`. So `∫_Ω∫_{Ωᶜ}|K|² ≤ C kⁿ∫_Ω e^{-c(r-√k d(x,z))}dV(x) ≤ Ckⁿ∑_{j<r} e^{-cj}V(shell of width 1/√k at distance ≤ (r-j)/√k)`; by (37) each shell has volume `≤C k^{-n} r^{2n-1}` when `r≥1`; for `r<1` use `V(Ω)≤Cr^{2n}/kⁿ≤Cr^{2n-1}/kⁿ`. Shells of `ball z ρ`: `ball z ((r-j)/√k) \ ball z ((r-j-1)/√k)`, last one a ball of radius ≤1/√k. Lemma 14 (ii) is the same with `p=1`; (i) and (iii) are the pointwise bounds (`u e^{-cu}≤Ce^{-cu/2}`).
`encard_shell_le`: the balls `B(x,(δ/2)/√k)`, `x∈Λ` in the shell, are disjoint, of volume `≥c(δ/2)^{2n}k^{-n}` (`le_ball`; if `(δ/2)/√k>diam X`, `Λ` has at most one point, or `X` is a point — treat it apart) and lie in the shell `B(z,(r+2δ)/√k)\B(z,(r-2δ)₊/√k)` of volume `≤C r^{2n-1}k^{-n}` for `r≥1`.

## A5 `Density.lean` (Section 6.3)
Lemma 13 as in the paper: (26) at `r`, minus the points of the shell `B((r+δ)/√k)\B(r/√k)`, Lemma 12 and (34): `∫_ΩK_k ≥ crit·kⁿν(Ω)-Ck^{n-1/2}V(Ω)`, `V(Ω)≤Cr^{2n}/kⁿ` and `r/√k≤diam X` give an error `≤C r^{2n-1}`; divide by `kⁿν(Ω)≥c r^{2n}` (β is bounded below, `le_ball`).
`hν` gives `crit·ν(Ω)=∫_Ωβ dV`. (38) holds for all `r>0`: take `K≥crit`, so for `r<1` the left side is `≤0`. `r≥1` is needed for (39): for small `r` and `z∈Λ_k` the quotient is `≥c r^{-2n}`. NOTEBOOK.
Theorem 3: a separated array has some `δ≤1`; if `R/√k≤ρ≤diam X` then `k≥(R/diam)²≥k₀` for `R≥R₀`, and `r=ρ√k≥R≥1`. Conversion to `ℝ≥0∞`: `ν(ball)` finite and positive. If `diam X = 0` the family is empty for `R>0`: fine, `⨅=⊤`, `⨆=0`.
Corollary 1: `liminf`/`limsup` with `ofReal(crit ∓ M/R)→ofReal crit`.

## A6 `Equidistribution.lean` (Section 7.1, 7.2)
* Lemma 15: `K(x,a)`; `∫ℓ_a conj K(x,a)dV(x)=ℓ_a(a)=1` by `reproducing` (with (5)); `K(x,x)=∑_a conj?`: apply `hexp` to `s=K(·,x)`: `K(x,x)=∑_aK(a,x)ℓ_a(x)`, `K(a,x)=conj K(x,a)`.
* (40): the paper's proof (`A₁`, `A₂`), with Lemma 14 and `encard_shell_le`. `submean` with `p=1` for `x↦K_k(x,y)`: `∑_{a}|K(x,a)|≲kⁿ∑∫_{B(a,(δ/2)/√k)}|K(x,y)|dV(y)`. (41): integrate (34).
* Theorem 1: (40)/(41); for `r≥diam X`… note `ball x r=X` only for `r>diam X`; for `r=diam` use (40). For `1/√k≤r≤diam`, `R=r√k≥1`. `ν(B)≥c r^{2n}`.
* Lemma 5: (40) gives `#(F∩B)≥c R^{2n}-CR^{2n-1}>0` for `R` large; if `R/√k>diam X` the ball is `X` and `F≠∅` by (41).
* Corollary 2: Lemma 6 with `d=⌊(1±ε)k⌋-k` (absolute value), `d/k→ε`; the constants stay bounded. The array at level `k` uses `F` at level `k±d`.
* `density_fekete`: at level `k`, `F` has level `k'=⌊ρk⌋`; `#(F_{k'}∩B(x,r))/kⁿν(B)`, `R'=r√k'`; use (40) at level `k'`: ratio `=crit(k'/k)ⁿ(1+O(1/R'))`, `k'/k→ρ` uniformly as `k≥(R/diam)²→∞`. Needs `diam X>0`, true since `hn`, `VolumeBounds` … if `diam X=0`: `X` is a point with `V({x})≤C r^{2n}→0`, contradicting that `V` is positive on open sets.

## A7 `Wasserstein.lean` (Section 7.3)
* `wasserstein` (our Mathlib-only definition) equals `TauCeti.wassersteinEDist 1` for probability measures (unfold; `IsCoupling` is equality of the marginals; `eLpNorm … 1 = ∫⁻`). Strong duality: `TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace` (compiled in the store).
* `wasserstein_le_of_complex_coupling`: for a real 1-Lipschitz `f`: `∫f d(μ-ν)=Re ∑_a∫(f(a)-f(y))w_a(y)dV(y) ≤ ∑_a∫d(a,y)|w_a(y)|dV`; then duality. This is the proof of (43) in the paper.
* `withDensity`: duality with `f-f(x₀)`, `|f-f(x₀)|≤diam X`.
* Lower bound: `f=dist(·,F)`; `∫f dν≥δν(X\⋃B(a,δ))≥δ(1-Cδ^{2n}#F)`, `δ=c/√k`.
* Upper bound: `w_a(y)=N⁻¹ℓ_a(y)conj K(y,a)` (Lemma 15) couples `μ_k` with `ν_k=N⁻¹K_k(y,y)dV`; `|w_a|≤N⁻¹|K(y,a)|`; Lemma 14 (iii). Then `W(ν_k,ν)≤C‖ν_k-ν‖≲k^{-1/2}` by (34), (41), and the triangle inequality (duality or Tau Ceti).
