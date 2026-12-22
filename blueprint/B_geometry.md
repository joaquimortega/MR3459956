# Layer B: geometry and ∂̄ (`Dbar/*`, `Geometry/*`)
The paper quotes the estimates (8), (9), (34) ([Ber03, Lin01, Tia90, Zel98]), (10), the volume asymptotics ([Blü90]) and Demailly–Nadel. Here they are proved, from Hörmander's theorem on `ℂⁿ` (`FH.hormander`, vendored) and a gluing argument.

## B0 `Dbar/Local.lean`
`levi_eq`: definitions unfold (`hess u z v w = fderiv (fderiv u) z v w`).
`exists_holomorphic_near`. Translate to `c=0`. Smooth cut-offs: `θ=1` on `B(5ρ/2)`, support in `B(3ρ)`; `θ₂=1` on `B(3ρ)`, support in the interior of `B(4ρ)`. `κ:ℝ→ℝ` smooth, convex, nondecreasing, `κ(t)=0` for `t≤(9ρ/4)²`, `κ'≥a>0` for `t≥(5ρ/2)²` (e.g. a primitive of a smooth transition). `Ψ_R=θ₂ψ+R κ(|z|²)`.
Levi: `levi(κ(|z|²))(v)=κ'|v|²+κ''|⟨z,v⟩|²≥κ'|v|²`. On `B(3ρ)`: `levi Ψ_R≥K|v|²` since `Ψ_R=ψ+Rκ`. Outside: `levi(θ₂ψ)≥-C_ψ|v|²` (compact support, continuous second derivatives) and `Rκ'≥Ra`: fine for `R≥R₁(ψ)`.
Apply `FH.hormander` with `c=K`, weight `Ψ_R` and `F=∂̄(θg)` (closed; extended by 0): `u_R` smooth, `∂̄u_R=F`, `∫|u_R|²e^{-Ψ_R}≤K⁻¹∫|F|²e^{-Ψ_R}`. On `B(9ρ/4)`: `F=∂̄g`, `Ψ_R=ψ`. On `B(3ρ)\B(9ρ/4)`: on `B(5ρ/2)` still `F=∂̄g` and `Ψ_R≥ψ`; on `5ρ/2≤|z|≤3ρ`: `e^{-Rκ}≤e^{-Rκ((5ρ/2)²)}→0`. So for `R` large the right side is `≤K⁻¹(∫_{B(3ρ)}|∂̄g|²e^{-ψ}+ε)`. `h=θg-u_R` is entire; `Ψ_R=ψ`, `θ=1` on `B(2ρ)`. ∎ (`g` is only smooth on `W`: `θg` is smooth on `ℂⁿ`.)

## B1 `Geometry/Volume.lean`
`IsVolume` ⇔ `= TauCeti.riemannianVolume 𝓘(ℝ,Cn n) X`: the density of the Riemannian volume in the chart at `a`, for the basis `realVec` (orthonormal for the real inner product `re⟨·,·⟩` of `Cn n`, whose volume is `volume`). Uniqueness: cover by countably (finitely) many chart domains, disjointify. Then balls and shells: finite-dimensional real dimension `finrank ℝ (Cn n)=2n`.
Balls and shells:
 * `X` is complete, so `expDomain = univ` and each `y` is `exp_x v`, `‖v‖ = dist x y` (`Geodesic/Minimizing`: `exists_riemannianExp_eq_and_norm_eq_dist`). So the shell is contained in `exp_x {r ≤ ‖v‖ < r+t, ‖v‖ ≤ diam X}`.
 * `(x,v) ↦ exp_x v` is jointly smooth (`Geodesic/Flow/Basic`: `contMDiffOn_maximalGeodesic`, with `exp_x v = maximalGeodesic x v 1`) and `{‖v‖ ≤ diam X}` is compact in `TX`: `exp_x` is Lipschitz on this ball with a constant independent of `x`.
 * No injectivity: `LipschitzOnWith.hausdorffMeasure_image_le` with `μH[2n]`, and `V ≤ C μH[2n]` from the charts (`isAddHaarMeasure_hausdorffMeasure`, bi-Lipschitz charts, bounded density). So `V(shell) ≤ C((r+t)^{2n} - r^{2n}) ≤ C' t (r+t)^{2n-1}`.
 * `ball_le` is the case `r = 0` (`ball x 0 = ∅`). `le_ball`: `VolumeDensity/SmallBalls` (`IsCompact.exists_pos_exists_isOpen_superset_riemannianVolume_eball_lower_bound`) for `r ≤ R`, monotonicity for `R ≤ r ≤ diam X`. The same theorem is the lower half of `tendsto_volume_ball`; the upper half, uniform in `x`, is not in the library (`eventually_riemannianVolume_ball_bounds` is at a fixed centre): use the chart at `a`, where near `a` the distance is `(1±η)`-comparable to the norm of `T_aX` (`MetricBridge`) and the density is `(1±η)√det gram(a)`, and compactness.
If `workers/reports/MR2956935.md` exists when this module is done, its `Manifold/Volume.lean` may be vendored with attribution instead.

## B2 `Geometry/Atlas.lean`
For `a∈X` choose `i` with `a∈U i`, and a ball `closedBall (e a) (4ρ_a)` in `(e_a)(source∩U i)`, `e_a=chartAt a`; the preimages of the balls of radius `ρ_a/4` cover `X`; finite subcover. To have a common `ρ`, cover further: replace each ball by finitely many balls of radius `ρ=min ρ_a/8` with centres in it. Distance: locally comparable (Mathlib `eventually_riemannianEDist_le_edist_extChartAt`; Tau Ceti `Riemannian/MetricBridge`: `exists_open_lipschitzOnWith_extChartAt`, `exists_open_edist_le_mul_edist_extChartAt_tangentSpace`; `Distance/LocalComparison`); on the compact set of pairs at distance `≥η` both distances are bounded above and below. `surj`: if `dist(x,y)<ρ/A`, the comparison and connectedness, or: the image under `(e j).symm` of `closedBall (c j)(4ρ)` contains the metric ball of radius `inf dist(sym(closedBall 3ρ), complement of sym(ball 4ρ))>0`; enlarge `A`. `w j = √det gram` in the chart (positive, smooth).
`e j ∈ atlas`.

## B3 `Geometry/Sections.lean`
Transition: `|s_i|²e^{-φ_i}` independent of `i` by `φ_sub`. `val_mul_conj_val`: `s_i(x)=g_{ij}s_j(x)`, `conj` likewise, `|g_ij|²e^{-φ_i}=e^{-φ_j}`. Continuity follows (locally one frame). `injOn_val`: `val s=0 ⇒ s_{idx x}(x)=0 ⇒ s_i(x)=0` for all `i` with `x∈U i`; outside `U i`, `s_i=0` by definition.
Finite dimension: sup norm `‖s‖=max|val s|` (continuous on compact `X`); the unit ball is compact by Montel in finitely many charts (Tau Ceti `Analysis/Complex/HolomorphicFunctions/Montel/Basic`, `TauCeti.montel`): from a bounded sequence extract local uniform limits in the charts; they glue. Then `FiniteDimensional.of_isCompact_closedBall₀`. `X` may be empty.
`mul_mem`: `(s·t)_i=s_i t_i` is a section of `L^{k+l}`; `idx` for `L.pow k` is by definition the same as for `L` (proof irrelevance), `e^{-kφ/2}e^{-lφ/2}=e^{-(k+l)φ/2}`.

## B4 `Geometry/Regular.lean`
Chart `j` with `x∈` ball of radius `ρ`, `a=e x`, weight `kφ`, `φ=φ_i∘e.symm`; `φ(a+w)=φ(a)+2Re(∂φ(a)·w)+O(|w|²)`. With `F(w)=f(a+w)e^{-k∂φ(a)·w-kφ(a)/2}`: `|F(w)|=|f|e^{-kφ/2}·e^{O(k|w|²)}`; on `|w|≤C/√k` the last factor is bounded.
(10): sub-mean value for `|F|^p` (mean value property on balls of `ℂⁿ` + Jensen; see `FockHypersurfaces/BasicEstimate.lean`, `Norms.lean`), on a ball of radius `min(δ/A, ρ)/√k`; `√k≥1`; density `w` bounded.
Lemma 4: Cauchy's estimate for `F` on `|w|≤r/√k` gives `|F(w)-F(0)|≤C√k M|w|`, and `| |f|e^{-kφ/2}(a+w)-|F(w)| |≤Ck|w|²M≤C√k M|w|`. Global Lipschitz: near points in one chart; points at distance `≥c/√k`: `| |s x|-|s y| |≤M≤(√k/c) M dist`. Case `M<0` impossible (`X` nonempty when `x` is given).

## B5 `Geometry/Gluing.lean`
`exists_section_near`. Write `ψ_j=φ_{i j}∘e_j.symm`, `B_j(t)=ball (c j) t`, `X_j(t)=e_j.symm(B_j(t))`, `|g|` pointwise norm. Partition of unity `χ_l` smooth, `supp χ_l⊂X_l(3ρ/2)`, `∑χ_l=1` (the `X_l(ρ)` cover). If `energy g=0` then `∂̄g=0` on all `X_j(3ρ)`, `g` is a section (put 0 outside `U i`): done. Otherwise iterate from `g⁰=g`:
1. Given smooth `g^m`, `exists_holomorphic_near` in each chart with `ε=energy(g^m)/N` (or `=2^{-m}energy(g)/N`) gives holomorphic `h_l^m` on `B_l(2ρ)` with `∫_{B_l(2ρ)}|g^m_l-h_l^m|²e^{-ψ_l}≤(2/K)E_m`, `E_m=energy(g^m)+2^{-m}…`.
2. `g^{m+1}=∑χ_l h_l^m` (transported to every frame by the transition functions; smooth). `g^{m+1}-g^m=∑χ_l(h_l^m-g^m)`: `‖g^{m+1}-g^m‖_{L²(V)}²≤CE_m/K`.
3. `∂̄g^{m+1}=∑∂̄χ_l·(h_l^m-g^m)` on `X` (since `∑∂̄χ_l=0`, `h_l^m` holomorphic). In the chart `j` on `B_j(3ρ)`: a point where `∂̄χ_l≠0` lies in `X_l(3ρ/2)`, so `energy(g^{m+1})≤C∑_l∫_{B_l(2ρ)}|h_l^m-g^m|²e^{-ψ_l}≤(C₁/K)E_m`. `C₁` depends on the atlas and the `χ_l` only (change of variables between charts by the volume density `w`, `∂̄(χ∘e_j.symm)` bounded). With `ε=2^{-m}energy(g)/N` and `K≥8C₁`: `E_{m+1}≤¼(E_m+2^{-m}E_0)`, so `E_m≤C2^{-m}E_0`.
4. Limit: `h_l^{m+1}-h_l^m` is holomorphic with summable `L²(B_l(2ρ))` norms, so `h_l^m→h_l` locally uniformly, `h_l` holomorphic; `g^m→h_l` in `L²` of compact parts of `X_l(2ρ)`. So the `h_l` agree on overlaps (a.e., hence everywhere) up to transition functions and define `s∈E.sections`; `‖g-s‖≤∑‖g^{m+1}-g^m‖≤C√(energy g/K)`. ∎
Suggestion: work with the scalar functions in the fixed frame of each chart and define `s_i(x)=g_{i,i l}(x)h_l(e_l x)`.

The real manifold structure, needed for smoothness of the charts:
```lean
example : IsManifold 𝓘(ℝ, Cn n) ∞ X := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' ↦ ?_
  have h := (contDiffGroupoid ∞ 𝓘(ℂ, Cn n)).compatible he he'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  exact h.1.restrict_scalars ℝ
```

## B6 `Geometry/Curvature.lean`
`levi_comp_holomorphic`: second derivative chain rule, `D²(u∘F)(v,v)=D²u(F'v,F'v)+Du(D²F(v,v))`, and `D²F(iv,iv)=-D²F(v,v)`. (See `FockHypersurfaces/Levi.lean`.) `levi_log_norm_sq`: `log|g|²=2Re log g` locally, or from the previous one with `u=log|·|²` on `ℂ` harmonic.
Matrix form: hermitian form; under `F`, `H'=ᵗJ H J̄`, `det H'=|det_ℂ J|²det H`, and the real Jacobian of `F` is `|det_ℂ J|²` (Mathlib `LinearMap.det_restrictScalars`). So the densities in different charts and frames agree: existence of `ν` by gluing on a finite cover, uniqueness as for the volume.
(33): both `ν` and `V` are given by densities in charts; the quotient at `x` is `2ⁿn!det H/√det gram`, independent of the chart, `=2ⁿn!/D(x)`, and `1/(πⁿD)/crit=(2π)ⁿn!/(πⁿD)`. The hypothesis `hD` gives it at each `x` in the chart at `x`.

## B7 `Geometry/Normal.lean`
Taylor at `a=e x`: `φ(a+w)=φ(a)+2Re(∂φ(a)w+½∑∂_j∂_kφ(a)w_jw_k)+levi φ a w+O(|w|³)`. `q_x(z)=φ(a)/2+(…)(A z)` polynomial. `A`: `levi φ a` is a positive hermitian form, bounded above and below for `x∈K` (compactness and finitely many charts: the positive infimum over the compact set of `(x,v)`, `|v|=1`); take `A=H^{-1/2}` (or any linear isometry from a basis orthonormal for `levi`; Gram–Schmidt) — no continuity in `x` needed, only the bounds. `r₀` small for `C|z|³≤|z|²/4`.
`exists_localModel`: `fr₀ x z=g_{i,idx y}(y)e^{φ_{idx y}(y)/2-q(z)}`, `y=T₀ x z`; `|fr₀|=e^{φ_i(y)/2-Re q}=e^{|z|²/2+ε}`, `|ε|≤C|z|³/2,|z|²/8`. `(L.pow k).val s y=s_{idx y}(y)e^{-kφ_{idx y}/2}`. `J₀ x z=w_j(a+Az)|det_ℂ A|²`, for `x∉K` anything. `D_eq`: `|det_ℂA|²det H_e=1`; change of chart from `e j` to `chartAt x` multiplies both `det H` and `w` by the same Jacobian; `w_j=√det gram` a.e. hence everywhere by continuity.

## B8 `Geometry/Positive.lean`
Atlas subordinate to `L.U`; `a₀>0` with `levi≥a₀|v|²` in all charts on `closedBall 4ρ`; for `L^k`, `K=a₀k`.
* Approximation. For `x`, `M`, `f`: in normal coordinates `g=χ(√k z/M)·f(√k z)·(frame)`, i.e. `g_i(y)=χf·e^{kq}`, extended by 0, and by the transition functions to all frames. `|g|=|χ f(w)|e^{-|w|²/2-ε}`, with `|ε|≤CM³/√k≤1` for `k≥k₀(M)`. `∂̄g=f∂̄χ·e^{kq}`, `|∂̄χ|≤C√k/M`: `energy g≤C(k/M²)k^{-n}∫_{|w|<M}|f|²e^{-|w|²}`. `exists_section_near`: `‖g-s‖²≤(C/k)energy=(C/M²)k^{-n}∫…`. The two estimates of `IsApprox` follow by the change of variables, `g=0` outside.
* Peak: `f=1`, `M=k^{1/6}` (then `CM³/√k≤C`), the energy only sees `M/2<|w|<M`: `‖g-s‖²≤Ck^{-n}e^{-k^{1/3}/8}`; `|s(x)-g(x)|²≤Ck^n‖g-s‖²` by `norm_rpow_le_of_holomorphic` for the function `g-s`, holomorphic near `x`; `kⁿ‖g‖²=∫χ²e^{-|w|²-2ε}J≤πⁿD(1+C/√k)` since `|e^{-2ε}-1|≤C|w|³/√k` on `|w|≤k^{1/6}`, `|J-D|≤C|w|/√k`. Normalize `s/s(x)`.
* Decay (9). Fix `y`. `D_y(x)=|Φ(x)-Φ(y)|²`, `Φ=(χ_j,χ_je_j)_j:X→ℝ^N` smooth with `c d(x,y)≤|Φ(x)-Φ(y)|≤C d(x,y)` (injective, immersive in charts, compactness). `τ=ε√(1+kD_y)`: `|∂̄τ|≤Cε√k`, `|levi τ|≤Cεk`, uniformly in `y`. `G_y` = smooth section with support in `B(y,C/√k)` with `s(y)=⟨s,G_y⟩` for all holomorphic `s` (radial bump in the coordinates of B4: `G=η·e^{…}/w`, by the mean value property), `‖G_y‖²≤Ckⁿ`, `‖∂̄G_y‖²≤Ck^{n+1}`. `K(·,y)=P G_y`, `v=G_y-PG_y⊥H⁰`. Then `v e^τ⊥H⁰` for the weight `kφ+τ` (bundle `L^k` with the metric `kφ+τ`), whose Levi form is `≥(a₀/2)k`, so `v e^τ` is the minimal solution and by `exists_section_near`
  `∫|v|²e^{τ}≤(C/k)energy(v e^τ)≤(2C/k)(∫|∂̄G|²e^τ+Cε²k∫|v|²e^τ)`. Fix `ε` small: `∫|v|²e^τ≤Ckⁿ`. If `d(x,y)≥C'/√k`, `v=-K(·,y)` near `x` and (10) gives `|K(x,y)|²≤Ckⁿe^{-τ(x)}∫|v|²e^τ·C≤Ck^{2n}e^{-c√k d}`. Near the diagonal: `|K(x,y)|²≤K(x,x)K(y,y)`, with `K(x,x)≤Ckⁿ` from (10).
  The metric `kφ+τ` is a `HermitianLineBundle` with the same `U,g` (define `twist`).

## B9 `Geometry/Big.lean` (last module; replaces [Siu84], [MM07, 2.3.30])
Let `a₀>0` be the lower bound of the Levi form of `A`; `L` semipositive. Fix `m₀` with `m₀a₀≥max(K₀,1)`. The gluing theorem applies to `L^k⊗A^{m₀}` with constants independent of `k`.
(i) `dim H⁰(L^k⊗A^{m₀})≥ckⁿ`, `k≥k₀`: near `x₀` the Levi form of `L` is `≥b>0`. For points `y` of a `R/√k`-separated set `Y_k` in a small ball at `x₀` (`#Y_k≥ckⁿ`), peak functions at `y`, cut off at radius `~√k⁻¹R/2`, corrected **in two steps**: first locally near `x₀` with `exists_holomorphic_near` (gain `1/(bk)`), then globally with gain `1/K₀` for `g₁=θh+(1-θ)g`, `∂̄g₁=(h-g)∂̄θ`. For `R` large the matrix `(s_y(y'))` is diagonally dominant (Schur; the errors are summable in `ℓ²`: use one vector-valued correction `∑c_y g_y` and compare `L²` norms: the map `c↦s` is injective since `‖s-∑c_yg_y‖²≤¼‖∑c_yg_y‖²`).
(ii) Take `p=m₀+1` large enough that `A^p` has a section `σ≠0` (peak sections). Choose finitely many polydiscs `P_i` (centre `a_i`, in linear coordinates of charts), whose halves cover `X`, where `σ` satisfies Weierstrass' condition: `σ=u·W`, `W` monic polynomial of degree `d_i` in the last variable (proof below). For `s∈H⁰(L^k⊗A^{m₀})`: `s=q_iσ+r_i`, `r_i=∑_{j<d_i}a_{ij}(z')w^j`. Impose that all `a_{ij}` vanish at `a_i'` to order `T=Λk`: `≤C(Λk)^{n-1}` linear conditions, `<ckⁿ` for `k` large. So there is `s≠0` with these conditions.
(iii) Let `N(s)=max_i inf_q sup_{P_i^{(1/2)}}|s-qσ|` (norms in fixed frames of the polydiscs). By Schwarz `sup_{P_i^{1/2}}|r_i|≤C2^{-T}·sup_{P_i}|r_i|≤C2^{-T}inf_q sup_{P_i}|s-qσ|·C`. On the other hand, `inf_q sup_{P_i}|s-qσ|≤Ce^{Ck}N(s)`: patch the local quotients `q_l` on `P_l^{1/2}`, `|q_l-q_{l'}|≤C e^{Ck}N(s)` (division by `σ`, maximum principle), with a partition of unity and one ∂̄-equation on a neighbourhood of `P_i` (`exists_holomorphic_near` with a weight like `|z|²`). So `N(s)≤C e^{Ck}2^{-Λk}N(s)`; for `Λ` large `N(s)=0`, `s` is divisible by `σ` in every `P_i^{1/2}` and `s/σ` is a nonzero section of `L^k⊗A^{m₀-p}=L^k⊗A⁻¹`.
(iv) `IsSemipositive.exists_localModel`: `σ∈H⁰(L^N⊗A⁻¹)`, `σ≠0`: the points of positive curvature form an open set, on which `σ` does not vanish identically (identity theorem, `X` connected); choose `x` there. For `f` as in `HasApprox` at the level `k`: build `s'∈H⁰(L^{k-Nm₀}⊗A^{m₀})` as in (i) (two steps) and `s=s'σ^{m₀}/c`, `c` the value at `x`; in the normal coordinates `σ^{m₀}` is `c(1+O(M/√k))` on the ball of radius `M/√k`, and bounded on `X`.

Weierstrass step of (ii), (iii):
 * `σ ≢ 0` near each `a` (identity theorem, `X` connected); choose linear coordinates `(z',w)` with `σ(a',·) ≢ 0`, `δ` with `σ(a',ζ) ≠ 0` for `|ζ-a_n| = δ`, then `P'` with `σ ≠ 0` on `closure P' × {|ζ-a_n| = δ}`.
 * Power sums of the zeros of `σ(z',·)`: `p_m(z') = (2πi)⁻¹ ∮ ζ^m ∂_wσ/σ dζ`, holomorphic; `p_0 = d` is constant. This is `TauCeti.Analysis.Contour.Argument.PowerSum` (`sum_map_pow_zeroMultiset_eq_circleIntegral_fderiv`, `differentiableAt_sum_map_zeroMultiset`): **not compiled, but all its imports are**; the coordinator should compile it. Newton's identities give `W(z',w) = ∏(w - w_j(z'))` with holomorphic coefficients.
 * `u = σ/W := (2πi)⁻¹ ∮ σ/(W·(ζ-w)) dζ` is holomorphic without zeros and `σ = uW`.
 * Division: `q = (2πi)⁻¹ ∮ s/(W·(ζ-w)) dζ`, `r = s - qW = (2πi)⁻¹ ∮ (s/W)·(W(ζ)-W(w))/(ζ-w) dζ`, a polynomial in `w` of degree `< d` with holomorphic coefficients, linear in `s`, coefficients `≤ C sup|s|`, and `r = 0` when `s` is a multiple of `σ` (Cauchy). This gives `sup|r_i| ≤ C inf_q sup_{P_i}|s-qσ|`.
 The rest of (iii) is correct: Schwarz on polydiscs, `|g_{ij}^k| ≤ e^{Ck}`, `sup_{Ω'}|u| ≤ C sup_Ω|uσ|`, and `exists_holomorphic_near` with weight `|z|²`. Two details to write: the infimum need not be attained (use quotients with `N(s)+η`, `η → 0`), and the passage from `L²` to `sup` is applied to `q_l - h`, which is holomorphic, not to `q̃ - h`. `P_i` must lie in `B(c,2ρ)` of a chart where `closedBall c 4ρ` is allowed. Order of the constants: `m₀, R, c`; polydiscs; `C`; `Λ`; `k`.
In (i), `s` is not a linear function of `c`: use the linear map `c↦P(∑c_yg_y)`, `P` the orthogonal projection on `H⁰`; `‖g-Pg‖≤‖g-s‖≤¼‖g‖`, so its kernel is 0.
In (iv): take `g=χ(√k z/M)f(√k z)e^{kq}c/σ^{m₀}`, exact near `x`; the constant depends on `x`, `σ`, `m₀`, not on `M`.

## B10 `Geometry/Isotropic.lean`
`n=1`: `IsHermitianMetric` says that the metric at `y` in the chart at `y` is `λ(y)²|·|²`. `T₀ x` is holomorphic with bounded derivatives (Cauchy estimates; bi-Lipschitz). The metric pulled back by `T₀ x` is `μ_x(z)²|·|²`, `μ_x` continuous, equicontinuous in `x`. `a(x)=μ_x(0)`, `J₀ x z=μ_x(z)²`. Distances: `(1-η)a|z-z'|≤dist(T₀z,T₀z')≤(1+η)a|z-z'|` for `|z|,|z'|≤r(η)`: segments for the upper bound; for the lower bound, a path that leaves the ball is long. See Tau Ceti `Riemannian/Distance/LocalComparison`.
Uniformity in `x`: by `dist_le` a ball `B(0,r')`, `r'` independent of `x`, goes into one ball `4ρ` of a good atlas; Cauchy's estimate in that chart. The lower bound of the distance uses `surj`.

## Implementation notes
* B2: `surj` is obtained from a thickening of the image of `closedBall c 3ρ` under the chart inverse; connectedness is not used. The Lipschitz bound for the chart inverse compares with the chart at the image point (`exists_open_edist_le_mul_edist_extChartAt_tangentSpace`).
* B3: Montel is applied once, to the vector of the local functions in all the coordinate balls (`ℂᴺ`-valued, rescaled to the ball of radius 2). The compactness of the unit ball is proved in the image of `L.sections` in `∏ C(closed ball, ℂ)`; the sup norm of `|val s|` is not used.
* B4: the sub-mean value property in `ℂⁿ` is the one-variable inequality on the circles `θ ↦ e^{iθ}w` (`AnalysisToolkit.norm_rpow_le_circleAverage`), integrated over the ball with the rotation invariance of the volume. The first order Taylor error is bounded by `B|w|²`. Cauchy's estimate is the Schwarz lemma.
