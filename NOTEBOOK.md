# Notebook: Lev & Ortega-Cerdà, Equidistribution estimates for Fekete points on complex manifolds (MR3459956)
## Errata
(page, formula; the corrected statement is the one that is formalized)
1. **Normalization of the critical density** (Theorem 3, Corollary 1, Theorem 4, (33), Lemma 13, (40), (41), Section 7.2, Corollary 3, (47), (48), (49), (52)). With the usual convention `i∂∂̄φ = i∑φ_{jk̄}dz_j∧dz̄_k`, `(i∂∂̄|z|²)ⁿ = 2ⁿn! dm`, so (33) should read `(i∂∂̄φ)ⁿ = 2ⁿn! λ₁⋯λₙ dV` and the constant `1/(πⁿn!)` should be `1/((2π)ⁿn!)`; in dimension one `1/(2π)` and not `1/π`. Check: `ℂP¹`, `O(1)`, the total mass of `i∂∂̄φ` is `2π` and `dim H⁰(O(k)) = k+1`. Theorems 1 and 2 are not affected. Formula (34) is right as printed when `V` is the Riemannian volume.
2. Lemma 13, (39): false for small `r` (if `z ∈ Λ_k` the quotient is `≳ r^{-2n}`); it needs `r ≥ 1`. Theorem 3 only uses `r → ∞`.
3. Theorem 1: `O((r√k)^{-1})` is meant for `r√k ≥ 1`.
4. Lemma 11, proof: the strict inequality `‖s‖² < KC∫_Ω|s|²` fails for `s = 0`; `λ_N(Ω) > γ` follows with a larger `K`.
5. Theorem 6, proof: `|σ/√k| < M_k` should be `|σ| < M_k`. In the sampling part, the last display (sum over `|σ| ≤ M`) needs that the points of `Λ_k` far from `x₀` contribute little, which is (10) and the second estimate of Lemma 16.
6. Section 9: with the norm of Definition 5 for `p = ∞` the weights `e^{-|z|²}` in the sup norms (pp. 458, 462, 463) should be `e^{-|z|²/2}`, and the critical density in (47) for weak limits is one point per area `π`: `#(Σ∩B(y,r)) ≥ (1+ε)r²`.
7. Proposition 4, proof: "as in Theorem 6" should be "as in Lemma 6".
8. Misprints: Lemma 1, proof: the sums go to `N`, not `n`. Lemmas 10 and 11, proofs: `B(x,·)` should be `B(z,·)`. Definition 4: `Λ_K` should be `Λ_k`. (39): parenthesis. Section 7, proof of Theorem 1: `B(z,R-δ/√k)` should be `B(z,(R-δ)/√k)`. Section 9.1: in the averaged inequality `dν` should be `dμ_k`; `μ_k((x,(R+cr)/√k))` lacks the `B`. p. 463: `D⁺(Λ)<1` should be `D⁺(Σ)<1`.
9. Theorem 9, proof (p. 460): the function defined as `0` for `d>2C/√k` and `1` for `d<C/√k` is `χ_{λ,k}`, not `g_λ`; `‖u‖²≤ε` should be `≤ε/k`; and `k⁻¹∑_{λ'≠λ}|g_λ(λ')|²≤ε` should be without `k⁻¹`: with it, (ii) and (iii) of Proposition 2 do not follow.
## Simplifications and remarks
1. (34) is needed only with an error `O(k^{n-1/2})`, which has an elementary proof (mean value property and peak sections).
2. The strict inequality in Corollary 1 holds in all dimensions: compactness and the uniqueness lemma for the Bargmann–Fock space.
3. Short proof that there are no sequences that are both sampling and interpolation for `BF²(ℂⁿ)` ([AFK14, GM13]): a sampling sequence is a uniqueness set for functions of polynomial growth relative to `e^{|z|²/2}`; apply this to `(z-σ₀)₁ g`, where `g` interpolates `1` at `σ₀` and `0` elsewhere.
4. Theorem 5 without singular metrics.
5. Proposition 1 directly in `L²`, without interpolation of operators.
