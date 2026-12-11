module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Group.Nat.Even

/-!
# Challenge: every integer `n ≥ 5` is `p + q + m²`

Specification for the statement that every integer `n ≥ 5` is the sum of two primes and a
positive square, and that `5` is optimal. Only Mathlib is imported. Every definition needed
to read the targets and their hypotheses is written below.

Targets:
* `TwoPrimesSquareChallenge.isTwoPrimesSq_iff`: `IsTwoPrimesSq n ↔ 5 ≤ n`, conditional on
  the three external statements below.
* `TwoPrimesSquareChallenge.isTwoPrimesSq_of_large`: every `N ≥ 10^36` is `p + q + m²`,
  conditional on the two analytic statements only (Helfgott's major-arc theorem and his large
  sieve for primes).
* `TwoPrimesSquareChallenge.isTwoPrimesSq_of_small`: every `5 ≤ n < 10^36` is `p + q + m²`,
  conditional on the Goldbach verification only.

The three external statements are definitions of propositions, not global axioms. They are
explicit arguments of the targets. Proving them is not a target. The target proof holes below
are intentional. The separate Solution must supply proofs. A successful comparison does not
prove the external inputs.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TwoPrimesSquareChallenge

open MeasureTheory

/-! ## The statement -/

/-- `n = p + q + m²` with `p`, `q` prime and `m ≥ 1`. -/
def IsTwoPrimesSq (n : ℕ) : Prop :=
  ∃ p q m : ℕ, p.Prime ∧ q.Prime ∧ 0 < m ∧ n = p + q + m ^ 2

/-! ## The three accepted external statements -/

/-- Binary Goldbach for every even `m` with `4 ≤ m ≤ B`. -/
def GoldbachUpTo (B : ℕ) : Prop :=
  ∀ m : ℕ, 4 ≤ m → m ≤ B → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q

/-- `e(t) = exp(2πit)`. -/
def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- External input 2: Helfgott, *Major arcs for Goldbach's problem* (arXiv:1305.2897),
Theorem 1.1, Gaussian smoothing `η(t) = e^{-t²/2}`.

For real `x ≥ 10^8`, a primitive character `χ` mod `q` with `1 ≤ q ≤ r = 300000`, and real
`δ` with `|δ| ≤ 4r/q`:
`∑_{n ≥ 1} Λ(n) χ(n) e(δn/x) e^{-(n/x)²/2} = I_{q=1} η̂(-δ) x + E x`, where
`|E| ≤ 5.281·10^{-22} + (650400/√q + 112)/√x`.

The main term is written as the one-sided integral `η̂(-δ) = ∫_0^∞ e^{-t²/2} e(δt) dt`. The
paper states this identity for `G_δ(1)` in its §4, where it is derived from the Mellin
transform over `(0, ∞)`. The paper's aside that `η̂(-δ) = √(2π) e^{-2π²δ²}` is the two-sided
transform; it cannot be the main term of a sum over `n ≥ 1` (at `δ = 0` it is twice the
one-sided value), so it is not used. -/
def HelfgottMajorArcsStatement : Prop :=
  ∀ x : ℝ, 10 ^ 8 ≤ x →
  ∀ q : ℕ, 1 ≤ q → q ≤ 300000 →
  ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
  ∀ δ : ℝ, |δ| ≤ 4 * 300000 / q →
    ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) * e (δ * n / x) *
        (Real.exp (-(n / x) ^ 2 / 2) : ℂ)) -
      (if q = 1 then
        (x : ℂ) * ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t ^ 2 / 2) : ℂ) * e (δ * t)
      else 0)‖ ≤
    x * (5281 / 10 ^ 25 + (650400 / Real.sqrt q + 112) / Real.sqrt x)

/-- Helfgott's major arcs `𝔐_{δ₀,r}` (*The ternary Goldbach problem*, (10.5)), as a
`1`-periodic subset of `ℝ`: arcs `|α - a/q| ≤ δ₀ r/(2qx)` for odd `q ≤ r`, and
`|α - a/q| ≤ δ₀ r/(qx)` for even `q ≤ 2r`, always with `gcd(a, q) = 1`. -/
def majorArcs (δ₀ r x : ℝ) : Set ℝ :=
  {α | ∃ (q : ℕ) (a : ℤ), 0 < q ∧ Int.gcd a q = 1 ∧
    ((Odd q ∧ (q : ℝ) ≤ r ∧ |α - a / q| ≤ δ₀ * r / (2 * q * x)) ∨
     (Even q ∧ (q : ℝ) ≤ 2 * r ∧ |α - a / q| ≤ δ₀ * r / (q * x)))}

/-- External input 3: Helfgott, *The ternary Goldbach problem* (arXiv:1501.05438),
Corollary 12.2.5, inequality (12.42): the large sieve for primes on `𝔐_{δ₀,Q₀}`.

The corollary is stated for `{a_n} ∈ ℓ¹ ∩ ℓ²` supported on primes, with `a_n = 0` for
`n ≤ √x`, `Q₀ ≥ 10^5`, `δ₀ ≥ 1`, `(20000 Q₀)² ≤ x/(2δ₀)`, `Q = √(x/(2δ₀))` and
`2Q₀ ≤ (2Q)^{0.6}`. Then
`∫_{𝔐_{δ₀,Q₀}} |∑ a_n e(αn)|² dα ≤ (log 2Q₀ + c₊)/(log 2Q + c_E) · ∑ |a_n|²`,
with `c₊ = 1.36` and `c_E = 1.3325822…`.

Only finitely supported sequences are assumed here, and `c_E` is rounded down to `1.3325`.
Both changes make this statement weaker than the published one. The circle `ℝ/ℤ` is
represented by `(0, 1]`. -/
def HelfgottLargeSieveStatement : Prop :=
  ∀ (x δ₀ Q₀ : ℝ) (s : Finset ℕ) (a : ℕ → ℂ),
    10 ^ 5 ≤ Q₀ → 1 ≤ δ₀ → (20000 * Q₀) ^ 2 ≤ x / (2 * δ₀) →
    2 * Q₀ ≤ (2 * Real.sqrt (x / (2 * δ₀))) ^ (3 / 5 : ℝ) →
    (∀ n ∈ s, n.Prime ∧ Real.sqrt x < n) →
    ∫ α in majorArcs δ₀ Q₀ x ∩ Set.Ioc 0 1, ‖∑ n ∈ s, a n * e (n * α)‖ ^ 2 ≤
      (Real.log (2 * Q₀) + 136 / 100) /
          (Real.log (2 * Real.sqrt (x / (2 * δ₀))) + 13325 / 10000) *
        ∑ n ∈ s, ‖a n‖ ^ 2

/-! ## Advertised targets

Only these three proofs are left blank. Solution must prove matching statements
using only `propext`, `Classical.choice`, and `Quot.sound`.
-/

/-- Every `n ≥ 5`, and no smaller `n`, is `p + q + m²` with `p`, `q` prime and `m ≥ 1`,
conditional on the Goldbach verification to `4·10^18` (Oliveira e Silva, Herzog and Pardi)
and on the two analytic inputs. -/
theorem isTwoPrimesSq_iff (hG : GoldbachUpTo (4 * 10 ^ 18))
    (hMaj : HelfgottMajorArcsStatement) (hLS : HelfgottLargeSieveStatement) (n : ℕ) :
    IsTwoPrimesSq n ↔ 5 ≤ n := by
  sorry

/-- The analytic half: every `N ≥ 10^36` is `p + q + m²`, conditional on the two analytic
inputs only. -/
theorem isTwoPrimesSq_of_large (hMaj : HelfgottMajorArcsStatement)
    (hLS : HelfgottLargeSieveStatement) (N : ℕ) (hN : 10 ^ 36 ≤ N) : IsTwoPrimesSq N := by
  sorry

/-- The computational half: every `5 ≤ n < 10^36` is `p + q + m²`, conditional on the
Goldbach verification only. -/
theorem isTwoPrimesSq_of_small (hG : GoldbachUpTo (4 * 10 ^ 18)) (n : ℕ)
    (h5 : 5 ≤ n) (hn : n < 10 ^ 36) : IsTwoPrimesSq n := by
  sorry

end TwoPrimesSquareChallenge
