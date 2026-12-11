module

public import TwoPrimesSquare.CircleMethod.Setup
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-!
# The prime mass `∑_p (log p · η(p/x))²` (minor-arc step 2)

We prove `∑_{p ∈ P(N)} (log p · η(p/x))² ≤ log(8N) · log 4 · x √π/2`.

**Method.**
* Chebyshev's bound `θ(n) = ∑_{p ≤ n} log p ≤ n log 4` follows from Mathlib's
  `primorial_le_four_pow`.
* Summation by parts, in discrete form: for `f` antitone and nonnegative,
  `∑_{p ≤ M} log p · f(p) ≤ log 4 · ∑_{1 ≤ n ≤ M} f(n)`. The induction carries the slack
  `(M log 4 - θ(M)) f(M) ≥ 0`.
* The sum is at most the integral (`AntitoneOn.sum_le_integral`), and
  `∫_0^∞ e^{-(t/x)²} dt = x√π/2` (`integral_gaussian_Ioi`).

This replaces the Rosser–Schoenfeld bound of the earlier blueprint. Everything in this file
is proved.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TwoPrimesSquare

open Finset MeasureTheory

/-- `log n` on primes, `0` elsewhere. -/
noncomputable def logPrime (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

/-- Chebyshev's function `θ(n) = ∑_{p ≤ n} log p`. -/
noncomputable def theta (n : ℕ) : ℝ := ∑ k ∈ range (n + 1), logPrime k

theorem logPrime_nonneg (n : ℕ) : 0 ≤ logPrime n := by
  unfold logPrime
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_lt.le)
  · exact le_rfl

/-- **Chebyshev's bound** `θ(n) ≤ n log 4`, from `n# ≤ 4ⁿ`. -/
theorem theta_le (n : ℕ) : theta n ≤ n * Real.log 4 := by
  have hprod : theta n = Real.log (primorial n) := by
    unfold theta logPrime primorial
    rw [← sum_filter, Nat.cast_prod, Real.log_prod]
    intro p hp
    have hpp := (mem_filter.mp hp).2
    exact_mod_cast hpp.ne_zero
  rw [hprod, ← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast primorial_pos n)
  exact_mod_cast primorial_le_four_pow n

/-- **Discrete summation by parts.** For `f` antitone and nonnegative on `ℕ`,
`∑_{n ≤ M} log n [n prime] f(n) ≤ log 4 ∑_{i < M} f(i + 1)`. -/
theorem sum_logPrime_mul_le (f : ℕ → ℝ) (hf : Antitone f) (hf0 : ∀ n, 0 ≤ f n) (M : ℕ) :
    ∑ n ∈ range (M + 1), logPrime n * f n ≤ Real.log 4 * ∑ i ∈ range M, f (i + 1) := by
  have key : ∀ M : ℕ, ∑ n ∈ range (M + 1), logPrime n * f n +
      (M * Real.log 4 - theta M) * f M ≤ Real.log 4 * ∑ i ∈ range M, f (i + 1) := by
    intro M
    induction M with
    | zero => simp [theta, logPrime, Nat.not_prime_zero]
    | succ M ih =>
      have hθ : theta (M + 1) = theta M + logPrime (M + 1) := by
        unfold theta
        rw [sum_range_succ]
      have hslack : 0 ≤ M * Real.log 4 - theta M := by linarith [theta_le M]
      have hmono : f (M + 1) ≤ f M := hf (Nat.le_succ M)
      rw [sum_range_succ (fun n => logPrime n * f n) (M + 1),
        sum_range_succ (fun i => f (i + 1)) M, hθ]
      have hprod := mul_le_mul_of_nonneg_left hmono hslack
      push_cast
      nlinarith [hprod, ih]
  have h := key M
  have hslack : 0 ≤ (M * Real.log 4 - theta M) * f M :=
    mul_nonneg (by linarith [theta_le M]) (hf0 M)
  linarith

/-- The Gaussian weight `g(t) = e^{-(t/x)²} = η(t/x)²`. -/
theorem η_sq (t : ℝ) : η t ^ 2 = Real.exp (-t ^ 2) := by
  unfold η
  rw [← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- `∑_{1 ≤ n ≤ M} e^{-(n/x)²} ≤ x√π/2`. -/
theorem sum_gauss_le {y : ℝ} (hy : 0 < y) (M : ℕ) :
    ∑ i ∈ range M, Real.exp (-(((i + 1 : ℕ) : ℝ) / y) ^ 2) ≤ y * Real.sqrt Real.pi / 2 := by
  set g : ℝ → ℝ := fun t => Real.exp (-(1 / y ^ 2) * t ^ 2) with hg
  have hanti : AntitoneOn g (Set.Icc 0 (0 + (M : ℝ))) := by
    intro s hs t ht hst
    simp only [hg]
    apply Real.exp_le_exp.mpr
    have h1 : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs.1 hst 2
    have h2 : 0 ≤ 1 / y ^ 2 := by positivity
    nlinarith
  have hsum := hanti.sum_le_integral
  have hpt : ∀ i : ℕ, Real.exp (-(((i + 1 : ℕ) : ℝ) / y) ^ 2) = g (0 + ((i + 1 : ℕ) : ℝ)) := by
    intro i
    simp only [hg, zero_add]
    congr 1
    field_simp
  simp_rw [hpt]
  refine hsum.trans ?_
  have hb : 0 < 1 / y ^ 2 := by positivity
  have hint : IntegrableOn g (Set.Ioi 0) := (integrable_exp_neg_mul_sq hb).integrableOn
  calc ∫ t in (0 : ℝ)..0 + M, g t = ∫ t in Set.Ioc 0 (M : ℝ), g t := by
        rw [zero_add, intervalIntegral.integral_of_le (by positivity)]
    _ ≤ ∫ t in Set.Ioi 0, g t := by
        refine setIntegral_mono_set hint ?_ ?_
        · exact Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
        · exact Filter.Eventually.of_forall fun t ht => ht.1
    _ = y * Real.sqrt Real.pi / 2 := by
        rw [integral_gaussian_Ioi]
        congr 1
        rw [show Real.pi / (1 / y ^ 2) = y ^ 2 * Real.pi by field_simp]
        rw [Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy.le]

/-- **The prime mass.** `∑_{p ∈ P(N)} (log p · η(p/x))² ≤ log(8N) · log 4 · x√π/2`. -/
theorem sum_w_sq_le (N : ℕ) (hN : 0 < N) :
    ∑ p ∈ P N, w N p ^ 2 ≤ Real.log (8 * N) * Real.log 4 * (x N * Real.sqrt Real.pi / 2) := by
  have hx := x_pos hN
  set g : ℕ → ℝ := fun n => Real.exp (-((n : ℝ) / x N) ^ 2) with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => (Real.exp_pos _).le
  have hanti : Antitone g := by
    intro m n hmn
    simp only [hg]
    apply Real.exp_le_exp.mpr
    have h1 : (m : ℝ) / x N ≤ n / x N := by gcongr
    have h0 : 0 ≤ (m : ℝ) / x N := by positivity
    nlinarith
  -- `w² ≤ log(8N) · log p · g(p)` on `P N`
  have hterm : ∀ p ∈ P N, w N p ^ 2 ≤ Real.log (8 * N) * (logPrime p * g p) := by
    intro p hp
    simp only [P, mem_filter, mem_range] at hp
    obtain ⟨hp4, hpr, -⟩ := hp
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
    have hle : Real.log p ≤ Real.log (8 * N) := by
      apply Real.log_le_log (by exact_mod_cast hpr.pos)
      exact_mod_cast (by omega : p ≤ 8 * N)
    unfold w logPrime
    rw [ite_eq_left hpr, mul_pow, η_sq]
    have hg' : g p = Real.exp (-((p : ℝ) / x N) ^ 2) := rfl
    rw [hg']
    have he := (Real.exp_pos (-((p : ℝ) / x N) ^ 2)).le
    have : Real.log p ^ 2 * Real.exp (-((p : ℝ) / x N) ^ 2) =
        Real.log p * (Real.log p * Real.exp (-((p : ℝ) / x N) ^ 2)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hle (mul_nonneg hlogp he)
  have hsub : ∑ p ∈ P N, logPrime p * g p ≤ ∑ n ∈ range (8 * N + 1), logPrime n * g n := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [P, mem_filter] at hp
      exact hp.1
    · intro n _ _
      exact mul_nonneg (logPrime_nonneg n) (hg0 n)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog4N : 0 ≤ Real.log (8 * N) := Real.log_nonneg (by linarith)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  calc ∑ p ∈ P N, w N p ^ 2 ≤ ∑ p ∈ P N, Real.log (8 * N) * (logPrime p * g p) :=
        sum_le_sum hterm
    _ = Real.log (8 * N) * ∑ p ∈ P N, logPrime p * g p := by rw [mul_sum]
    _ ≤ Real.log (8 * N) * ∑ n ∈ range (8 * N + 1), logPrime n * g n :=
        mul_le_mul_of_nonneg_left hsub hlog4N
    _ ≤ Real.log (8 * N) * (Real.log 4 * ∑ i ∈ range (8 * N), g (i + 1)) :=
        mul_le_mul_of_nonneg_left (sum_logPrime_mul_le g hanti hg0 (8 * N)) hlog4N
    _ ≤ Real.log (8 * N) * (Real.log 4 * (x N * Real.sqrt Real.pi / 2)) := by
        gcongr
        exact sum_gauss_le hx (8 * N)
    _ = Real.log (8 * N) * Real.log 4 * (x N * Real.sqrt Real.pi / 2) := by ring

end TwoPrimesSquare
