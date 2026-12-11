# External inputs

The targets in `Challenge.lean` take exactly three propositions as explicit arguments. They
are definitions of propositions, not axioms, and nothing in the repository proves them. Each
is stated so that it is implied by the published result it names. Where the Lean statement
differs from the source, it is weaker.

Platt's verification of GRH for conductors up to `4·10^5` is not a separate input. It is
used inside the proof of Helfgott's Theorem 1.1, which is assumed as a whole.

## 1. `GoldbachUpTo (4 * 10 ^ 18)`

Every even `m` with `4 ≤ m ≤ 4·10^18` is a sum of two primes.

* Source: T. Oliveira e Silva, S. Herzog, S. Pardi, *Empirical verification of the even
  Goldbach conjecture and computation of prime gaps up to 4·10^18*, Math. Comp. 83 (2014),
  2033–2060.
* Used only in `isTwoPrimesSq_of_small` (and hence `isTwoPrimesSq_iff`), through square
  absorption. That covers every `5 ≤ n < 10^36 + 4`.

## 2. `HelfgottMajorArcsStatement`

H. A. Helfgott, *Major arcs for Goldbach's problem*, arXiv:1305.2897, Theorem 1.1, Gaussian
smoothing `η(t) = e^{-t²/2}`. For real `x ≥ 10^8`, a primitive Dirichlet character `χ` mod
`q` with `1 ≤ q ≤ 300000`, and real `δ` with `|δ| ≤ 4·300000/q`:

`|∑_{n≥1} Λ(n) χ(n) e(δn/x) e^{-(n/x)²/2} − [q = 1] x ∫_0^∞ e^{-t²/2} e(δt) dt| ≤ x (5.281·10^{-22} + (650400/√q + 112)/√x)`.

Points to check against the paper before submission:

* **Normalisation of the main term.** The Lean statement uses the one-sided integral
  `∫_0^∞`. The paper's §4 writes `G_δ(1) = ∫_0^∞ η(t) e(δt) dt = η̂(−δ)`, derived from the
  Mellin transform over `(0, ∞)`. The paper also says in passing that
  `η̂_♥(−δ) = √(2π) e^{−2π²δ²}`. That is the two-sided transform, and at `δ = 0` it is twice
  the one-sided value. It cannot be the main term of a sum over `n ≥ 1`: by the prime number
  theorem `∑ Λ(n) e^{-(n/x)²/2} ~ x √(π/2)`. If the hypothesis were stated with the
  two-sided value it would be false, and the theorem would be vacuous.
* **Constants and ranges.** `x ≥ 10^8`, `r = 300000`, `|δ| ≤ 4r/q`, `5.281·10^{-22}`,
  `650400`, `112`. These were read from the arXiv text. Check them against the latest
  version, and record that version in `formalization.yaml`.
* **Characters.** Mathlib's `DirichletCharacter ℂ q` and `IsPrimitive` are used, with `χ`
  applied to `(n : ZMod q)`. For `q = 1` the only character is trivial and primitive.

Used only in `norm_SP_sub_le` (`MajorArc/SApprox.lean`), for `major_arc_estimate`. For each
character `χ` mod `q` (`q ≤ 2r₀ = 300000`), it is applied to the primitive character `χ*`
inducing `χ` (`χ.primitiveCharacter`, modulus the conductor `q* ≤ q`), with `x = 4N/7` and
`δ = βx`, `|δ| ≤ δ₀ r₀/q = 1.2·10^6/q ≤ 4r/q*`. The main term is used only for `q* = 1`.

## 3. `HelfgottLargeSieveStatement`

H. A. Helfgott, *The ternary Goldbach problem*, arXiv:1501.05438 (v2), Corollary 12.2.5,
inequality (12.42). Let `{a_n}` be supported on primes with `a_n = 0` for `n ≤ √x`. Let
`Q₀ ≥ 10^5`, `δ₀ ≥ 1`, `(20000 Q₀)² ≤ x/(2δ₀)`, `Q = √(x/(2δ₀))`, and
`2Q₀ ≤ (2Q)^{0.6}`. Then

`∫_{𝔐_{δ₀,Q₀}} |∑ a_n e(αn)|² dα ≤ (log 2Q₀ + 1.36)/(log 2Q + 1.3325) · ∑ |a_n|²`.

Here `𝔐_{δ₀,r}` is the union of the arcs `|α − a/q| ≤ δ₀r/(2qx)` (odd `q ≤ r`) and
`|α − a/q| ≤ δ₀r/(qx)` (even `q ≤ 2r`), with `gcd(a, q) = 1` (the book's (10.5)).

Differences from the source, all of which make the Lean statement weaker:

* only finitely supported sequences;
* `c_E = 1.3325822…` is rounded down to `1.3325`.

The circle `ℝ/ℤ` is represented by `(0, 1]`. Whether the arcs are open or closed does not
matter, because endpoints have measure zero.

Points to check: the exact form of (10.5) and of the hypotheses in the version cited, and
whether a later version of the book renumbers the corollary.

Used only in `minor_arc_estimate`.

## Not assumed

* **Rosser–Schoenfeld.** The earlier blueprint used `θ(y) < 1.01624 y`. For `N ≥ 10^36` the
  weaker `θ(y) ≤ y log 4` is enough. It is proved in this repository (`theta_le`, from
  Mathlib's `primorial_le_four_pow`). The budget with `log 4` is in
  `scripts/numerics/budget_1e36.py`.
* **The singular series and singular integral.** Both lower bounds are proved in Lean.
