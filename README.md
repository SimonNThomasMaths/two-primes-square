# Every integer `n ≥ 5` is `p + q + m²`

A Lean 4 formalization, arranged for submission to the Palomar registry, of the statement:

> Every integer `n ≥ 5`, and no smaller one, can be written `n = p + q + m²` with `p`, `q`
> prime and `m ≥ 1`.

The proof assumes three published results, which are explicit arguments of the theorems
(see `EXTERNAL_INPUTS.md`):

1. `GoldbachUpTo (4 * 10 ^ 18)`, the Goldbach verification of Oliveira e Silva, Herzog and
   Pardi;
2. `HelfgottMajorArcsStatement`, Helfgott, *Major arcs for Goldbach's problem*,
   Theorem 1.1;
3. `HelfgottLargeSieveStatement`, Helfgott, *The ternary Goldbach problem*, Corollary 12.2.5.

**Status: the proof is complete, conditional on the three hypotheses above.** There is no `sorry` outside the three deliberate holes in
`Challenge.lean`. All three Comparator targets depend only on `propext`,
`Classical.choice` and `Quot.sound`. What remains before submission (checking the
hypothesis statements against the sources, metadata, the Comparator run) is listed in
`REMAINING_WORK.md`.

## The argument

* **`n < 10^36`, square absorption.** Choose `m` with `n − m²` even and in `[4, 4·10^18]`,
  then apply Goldbach.
* **`N ≥ 10^36`, circle method.** This is Estermann's circle-method argument with explicit
  constants. The weighted count is
  `R(N) = ∑_{p+q+m²=N} log p log q η(p/x) η(q/x) ψ(m/√N)`, with a Gaussian `η`, `ψ = sin²(π·)`,
  `x = 4N/7`. It splits as `R(N) = ∫_𝔐 F + ∫_𝔪 F` over Helfgott's arcs `𝔐_{8, 150000}`.
  The major arcs give `𝔖(N) x √N j(7/4)` up to `x√N/100`. The minor arcs are at most
  `x√N/10`, by Helfgott's large sieve for primes. With `𝔖 ≥ 3/5` and `j ≥ 1/4`, this gives
  `R(N) ≥ x√N/25 > 0`.

## Layout

| File | Contents | Status |
|---|---|---|
| `Challenge.lean` | definitions, the three external statements, three target theorems (`sorry`) | final form |
| `Solution.lean` | verbatim copy of the definitions; proofs from the library | 3 of 3 targets clean |
| `comparator.json` | Comparator configuration | |
| `TwoPrimesSquare/Statement.lean` | library copy of the Challenge definitions | |
| `TwoPrimesSquare/SquareAbsorption.lean` | Goldbach ⇒ every `5 ≤ n < 10^36` | proved |
| `TwoPrimesSquare/CircleMethod/Setup.lean` | `S`, `T`, `F`, `R`, arcs | proved |
| `TwoPrimesSquare/CircleMethod/Orthogonality.lean` | `R(N) = ∫_𝔐 F + ∫_𝔪 F` | proved |
| `TwoPrimesSquare/CircleMethod/SingularSeries.lean` | `𝔖_{r₀}(N) ≥ 3/5` | proved |
| `TwoPrimesSquare/CircleMethod/LocalFactors.lean` | Gauss sums: `∑ A_N(q) = 𝔖_{r₀}(N)` over the arc moduli | proved |
| `TwoPrimesSquare/CircleMethod/Archimedean.lean` | `j(7/4) ≥ 1/4` | proved |
| `TwoPrimesSquare/CircleMethod/Parseval.lean` | Parseval for `S`, `‖T‖ ≤ √N` | proved |
| `TwoPrimesSquare/CircleMethod/PrimeMass.lean` | `θ(n) ≤ n log 4`, `∑ (log p η(p/x))² ≤ log(8N) log 4 · x√π/2` | proved |
| `TwoPrimesSquare/CircleMethod/ArcSummation.lean` | minor arcs reduced to a sup bound for `T` (summation by parts + large sieve) | proved |
| `TwoPrimesSquare/CircleMethod/MajorArc/Defs.lean` | arc moduli, widths, `S₀`, `J(L)`, `μ(q)/φ(q)` | proved |
| `TwoPrimesSquare/CircleMethod/MajorArc/Arcs.lean` | `∫_𝔐 F` as a sum over disjoint arcs | proved |
| `TwoPrimesSquare/CircleMethod/MajorArc/Characters.lean` | `e(an/q)` in Dirichlet characters; `g(1) = μ(q)`; both orthogonality relations | proved |
| `TwoPrimesSquare/CircleMethod/MajorArc/PrimeTail.lean` | `∑_{n ∉ P(N)} Λ(n) η(n/x) ≤ x/10^14` | proved |
| `TwoPrimesSquare/CircleMethod/MajorArc/SApprox.lean` | `S(a/q+β) ≈ (μ(q)/φ(q)) S₀(β)` in mean over `a`, from Helfgott | proved |
| `TwoPrimesSquare/CircleMethod/MajorArc/TApprox.lean` | `T(a/q+β) ≈ (G(a,q)/q) X F(βN)` | proved |
| `TwoPrimesSquare/CircleMethod/MajorArc/LocalBound.lean` | `\|A_N(q)\| q² ≤ 3326` for odd `q` | proved |
| `TwoPrimesSquare/CircleMethod/MajorArc/Gauss.lean` | the one-sided Gaussian transform: bounds and decay | proved |
| `TwoPrimesSquare/CircleMethod/MajorArc/Singular.lean` | `J(∞) = x X j(ν)` (Fourier inversion), tail of `J` | proved |
| `TwoPrimesSquare/CircleMethod/MajorArcs.lean` | `major_arc_estimate`: `\|Re ∫_𝔐 F − 𝔖 x X j\| ≤ x X/100` | proved |
| `TwoPrimesSquare/CircleMethod/TBound/Arith.lean` | Dirichlet approximation with `gcd(a, q) = 1`; `\|G(a,q)\|² ≤ 2q` (`≤ q` for odd `q`) | proved |
| `TwoPrimesSquare/CircleMethod/TBound/Kernel.lean` | `F(λ) = ∫_0^1 sin²(πs) e(λs²) ds`: `\|F\| ≤ 1/2`, and `\|F(λ)\| ≤ (7/4)/\|λ\|` for `\|λ\| ≥ 7/2` | proved |
| `TwoPrimesSquare/CircleMethod/TBound/ClassSum.lean` | `T(a/q + β) = (G/q) X F(βN) + E`, with `E` explicit | proved |
| `TwoPrimesSquare/CircleMethod/TBound/Weyl.lean` | Weyl's inequality for `T`, constant `1 + 2π` | proved |
| `TwoPrimesSquare/CircleMethod/TBound/SupBound.lean` | `‖T(α)‖ ≤ X/(2√r) + E(X, Q)` off `𝔐_{δ₀,r}` | proved |
| `TwoPrimesSquare/CircleMethod/MinorNumerics.lean` | numerical inequalities, uniform in `log N ≥ 82` | proved |
| `TwoPrimesSquare/CircleMethod/MinorArcs.lean` | `minor_arc_estimate`: `‖∫_𝔪 F‖ ≤ x√N/10` | proved |
| `TwoPrimesSquare/Assembly.lean` | the final theorems | proved from the above |
| `scripts/AuditSolution.lean` | `#print axioms` for the three targets | |
| `scripts/check_statement_copy.py` | checks the copies of the definitions are verbatim | |
| `scripts/verify.sh` | statement check, Comparator, build, audit | |
| `scripts/numerics/` | the numerical error budget (Python) | |
| `formalization.yaml` | Palomar metadata | |

## Building

Requires `elan`. The toolchain is pinned in `lean-toolchain` (v4.37.0-rc2), and Mathlib is
pinned in `lakefile.toml`.

```
lake exe cache get        # downloads compiled Mathlib
lake build                # builds TwoPrimesSquare, Challenge and Solution
lake env lean scripts/AuditSolution.lean
python3 scripts/check_statement_copy.py
```

The build prints `declaration uses 'sorry'` only for the three Challenge targets, as
intended. Expected audit output:

```
'TwoPrimesSquareChallenge.isTwoPrimesSq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoPrimesSquareChallenge.isTwoPrimesSq_of_large' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoPrimesSquareChallenge.isTwoPrimesSq_of_small' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Comparator (`scripts/verify.sh`) needs Linux, `bubblewrap`, an unprivileged user and a fresh
clone.
