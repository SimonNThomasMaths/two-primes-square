module

public import TwoPrimesSquare.CircleMethod.Setup
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The truncated singular series and its lower bound `𝔖_{r₀}(N) ≥ 3/5`

For odd squarefree `q`, the local factor of the singular series of `N = p₁ + p₂ + m²` is
`A_N(q) = ∏_{p | q} (N/p)/(p - 1)²`; even squarefree `q` contribute `0` because
`A_N(2) = 0`. We define the truncated series directly in this arithmetic form:
`𝔖_{r₀}(N) = ∑_{q ≤ r₀ odd squarefree} ∏_{p | q} (N/p)/(p - 1)²`.

The identification with the Gauss-sum form produced by the circle method is part of the
major-arc analysis (`MajorArcs.lean`).

**Lower bound.** Only `|(N/p)| ≤ 1` is used. Split the prime-factor sets of the `q` into
subsets of `{3, 5, 7, 11, 13}` and the rest:
`𝔖 ≥ ∏_{p ≤ 13} (1 - 1/(p-1)²) - ∏_{p ≤ 13} (1 + 1/(p-1)²) · (∏_{17 ≤ p ≤ r₀} (1 + 1/(p-1)²) - 1)`.
The last product is at most `exp(∑_{k ≥ 8} 1/(2k)²) ≤ exp(1/28) < 28/27`. This gives
`𝔖 ≥ 0.6720 - 1.3883/27 > 0.62`.

Everything in this file is proved.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TwoPrimesSquare

open Finset

/-- The Legendre symbol `(N/p)`: `0` if `p ∣ N`, `1` if `N` is a nonzero square mod `p`,
`-1` otherwise. -/
noncomputable def legendre (N p : ℕ) : ℝ := by
  classical
  exact if (N : ZMod p) = 0 then 0 else if IsSquare (N : ZMod p) then 1 else -1

theorem abs_legendre_le (N p : ℕ) : |legendre N p| ≤ 1 := by
  unfold legendre
  split_ifs <;> simp

/-- The local factor `(N/p)/(p - 1)²`. -/
noncomputable def localFactor (N p : ℕ) : ℝ := legendre N p / ((p : ℝ) - 1) ^ 2

/-- Odd squarefree `q` with `1 ≤ q ≤ r₀`. -/
def oddSqfree : Finset ℕ := (Icc 1 r₀).filter (fun q => Odd q ∧ Squarefree q)

/-- The truncated singular series `𝔖_{r₀}(N)`. -/
noncomputable def SS (N : ℕ) : ℝ := ∑ q ∈ oddSqfree, ∏ p ∈ q.primeFactors, localFactor N p

/-- The majorant `1/(p - 1)²` of a local factor. -/
noncomputable def bnd (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1) ^ 2

theorem bnd_nonneg (p : ℕ) : 0 ≤ bnd p := by unfold bnd; positivity

theorem abs_localFactor_le (N p : ℕ) : |localFactor N p| ≤ bnd p := by
  unfold localFactor bnd
  rw [abs_div, abs_of_nonneg (sq_nonneg ((p : ℝ) - 1))]
  exact div_le_div_of_nonneg_right (abs_legendre_le N p) (sq_nonneg _)

/-! ### `∑_{k ≥ 8} 1/k² ≤ 1/7` -/

theorem sum_inv_sq_Icc_le (M : ℕ) (hM : 7 ≤ M) :
    ∑ k ∈ Icc 8 M, 1 / (k : ℝ) ^ 2 ≤ (1 : ℝ) / 7 - 1 / (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hM' : (7 : ℝ) ≤ M := by exact_mod_cast hM
    have key : 1 / ((M + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    push_cast at key ⊢
    linarith

theorem sum_inv_sq_Icc_le' (M : ℕ) : ∑ k ∈ Icc 8 M, 1 / (k : ℝ) ^ 2 ≤ 1 / 7 := by
  by_cases hM : 7 ≤ M
  · have h1 := sum_inv_sq_Icc_le M hM
    have h2 : (0 : ℝ) ≤ 1 / M := by positivity
    linarith
  · rw [Icc_eq_empty (by omega)]
    norm_num

/-! ### The tail `∑_{17 ≤ p ≤ r₀} 1/(p - 1)² ≤ 1/28` -/

/-- Odd primes up to `r₀`. -/
def bigPrimes : Finset ℕ := (range (r₀ + 1)).filter (fun p => p.Prime ∧ p ≠ 2)

/-- The odd primes up to `13`. -/
def smallPrimes : Finset ℕ := {3, 5, 7, 11, 13}

theorem smallPrimes_subset : smallPrimes ⊆ bigPrimes := by
  intro p hp
  simp only [smallPrimes, mem_insert, mem_singleton] at hp
  simp only [bigPrimes, mem_filter, mem_range, r₀]
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem seventeen_le_of_mem {p : ℕ} (hp : p ∈ bigPrimes \ smallPrimes) : 17 ≤ p := by
  simp only [bigPrimes, smallPrimes, mem_sdiff, mem_filter, mem_range, mem_insert,
    mem_singleton] at hp
  obtain ⟨⟨-, hpr, hp2⟩, hns⟩ := hp
  by_contra hlt
  push Not at hlt
  interval_cases p <;>
    first | (norm_num at hpr; done) | (simp at hns; done) | exact absurd rfl hp2

theorem sum_bnd_tail_le : ∑ p ∈ bigPrimes \ smallPrimes, bnd p ≤ 1 / 28 := by
  have hsub : bigPrimes \ smallPrimes ⊆ (Icc 8 r₀).image (fun k => 2 * k + 1) := by
    intro p hp
    have h17 := seventeen_le_of_mem hp
    have hp' := hp
    simp only [bigPrimes, mem_sdiff, mem_filter, mem_range] at hp'
    obtain ⟨⟨hpr0, hpr, hp2⟩, -⟩ := hp'
    obtain ⟨k, hk⟩ := hpr.odd_of_ne_two hp2
    simp only [mem_image, mem_Icc]
    exact ⟨k, ⟨by omega, by omega⟩, hk.symm⟩
  calc ∑ p ∈ bigPrimes \ smallPrimes, bnd p
      ≤ ∑ p ∈ (Icc 8 r₀).image (fun k => 2 * k + 1), bnd p :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => bnd_nonneg p
    _ = ∑ k ∈ Icc 8 r₀, bnd (2 * k + 1) := by
        rw [sum_image]
        intro a _ b _ hab
        simp only at hab
        omega
    _ = 1 / 4 * ∑ k ∈ Icc 8 r₀, 1 / (k : ℝ) ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        unfold bnd
        push_cast
        ring
    _ ≤ 1 / 4 * (1 / 7) := by
        gcongr
        exact sum_inv_sq_Icc_le' r₀
    _ = 1 / 28 := by norm_num

theorem prod_tail_le : ∏ p ∈ bigPrimes \ smallPrimes, (1 + bnd p) ≤ 28 / 27 := by
  calc ∏ p ∈ bigPrimes \ smallPrimes, (1 + bnd p)
      ≤ ∏ p ∈ bigPrimes \ smallPrimes, Real.exp (bnd p) := by
        refine prod_le_prod₀ (fun p _ => by linarith [bnd_nonneg p]) fun p _ => ?_
        linarith [Real.add_one_le_exp (bnd p)]
    _ = Real.exp (∑ p ∈ bigPrimes \ smallPrimes, bnd p) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (1 / 28) := Real.exp_le_exp.mpr sum_bnd_tail_le
    _ ≤ 1 / (1 - 1 / 28) :=
        (Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)).le
    _ = 28 / 27 := by norm_num

/-! ### Reindexing by sets of prime factors -/

theorem primeFactors_injOn : Set.InjOn Nat.primeFactors (oddSqfree : Set ℕ) := by
  intro a ha b hb hab
  simp only [oddSqfree, coe_filter, Set.mem_ofPred_eq] at ha hb
  rw [← Nat.prod_primeFactors_of_squarefree ha.2.2, ← Nat.prod_primeFactors_of_squarefree hb.2.2,
    hab]

theorem image_subset_powerset : oddSqfree.image Nat.primeFactors ⊆ bigPrimes.powerset := by
  intro t ht
  simp only [mem_image, oddSqfree, mem_filter, mem_Icc] at ht
  obtain ⟨q, ⟨⟨hq1, hqr⟩, hodd, -⟩, rfl⟩ := ht
  rw [mem_powerset]
  intro p hp
  have hp' := Nat.mem_primeFactors.mp hp
  simp only [bigPrimes, mem_filter, mem_range]
  refine ⟨?_, hp'.1, ?_⟩
  · have := Nat.le_of_dvd (by omega) hp'.2.1
    omega
  · rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hp'.2.1)

theorem powerset_small_subset_image : smallPrimes.powerset ⊆ oddSqfree.image Nat.primeFactors := by
  intro t ht
  rw [mem_powerset] at ht
  have hprime : ∀ p ∈ t, p.Prime := by
    intro p hp
    have := ht hp
    simp only [smallPrimes, mem_insert, mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hpf : (∏ p ∈ t, p).primeFactors = t := Nat.primeFactors_prod hprime
  rw [mem_image]
  refine ⟨∏ p ∈ t, p, ?_, hpf⟩
  have hdvd : ∏ p ∈ t, p ∣ 15015 := by
    have : ∏ p ∈ smallPrimes, p = 15015 := by decide
    rw [← this]
    exact prod_dvd_prod_of_subset _ _ _ ht
  have hpos : 0 < ∏ p ∈ t, p := prod_pos fun p hp => (hprime p hp).pos
  simp only [oddSqfree, mem_filter, mem_Icc]
  refine ⟨⟨hpos, ?_⟩, ?_, ?_⟩
  · have := Nat.le_of_dvd (by norm_num) hdvd
    simp only [r₀]
    omega
  · rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h2
    have : 2 ∈ t := by
      rw [← hpf]
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hpos.ne'⟩
    have := ht this
    simp [smallPrimes] at this
  · have := Nat.squarefree_prod_primeFactors (∏ p ∈ t, p)
    rwa [hpf] at this

/-! ### The lower bound -/

/-- `∑_{q ≤ r₀ odd squarefree} ∏_{p | q} h(p) ≥ 3/5` whenever `|h(p)| ≤ 1/(p - 1)²`. -/
theorem three_fifths_le_sum (h : ℕ → ℝ) (hh : ∀ p, |h p| ≤ bnd p) :
    3 / 5 ≤ ∑ q ∈ oddSqfree, ∏ p ∈ q.primeFactors, h p := by
  classical
  rw [← sum_image (f := fun t => ∏ p ∈ t, h p) primeFactors_injOn]
  set Tset := oddSqfree.image Nat.primeFactors
  rw [← sum_sdiff powerset_small_subset_image, ← prod_one_add]
  -- the rest is at least `-(∏_{big} (1 + bnd) - ∏_{small} (1 + bnd))`
  have hrest : -(∏ p ∈ bigPrimes, (1 + bnd p) - ∏ p ∈ smallPrimes, (1 + bnd p)) ≤
      ∑ t ∈ Tset \ smallPrimes.powerset, ∏ p ∈ t, h p := by
    calc -(∏ p ∈ bigPrimes, (1 + bnd p) - ∏ p ∈ smallPrimes, (1 + bnd p))
        = -∑ t ∈ bigPrimes.powerset \ smallPrimes.powerset, ∏ p ∈ t, bnd p := by
          rw [sum_sdiff_eq_sub (powerset_mono.mpr smallPrimes_subset), prod_one_add,
            prod_one_add]
      _ ≤ -∑ t ∈ Tset \ smallPrimes.powerset, ∏ p ∈ t, bnd p := by
          refine neg_le_neg (sum_le_sum_of_subset_of_nonneg
            (sdiff_subset_sdiff image_subset_powerset le_rfl) fun t _ _ => ?_)
          exact prod_nonneg fun p _ => bnd_nonneg p
      _ ≤ ∑ t ∈ Tset \ smallPrimes.powerset, ∏ p ∈ t, h p := by
          rw [← sum_neg_distrib]
          refine sum_le_sum fun t _ => ?_
          have habs : |∏ p ∈ t, h p| ≤ ∏ p ∈ t, bnd p := by
            rw [abs_prod]
            exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p _ => hh p
          linarith [neg_abs_le (∏ p ∈ t, h p)]
  have hsplit : ∏ p ∈ bigPrimes, (1 + bnd p) =
      (∏ p ∈ bigPrimes \ smallPrimes, (1 + bnd p)) * ∏ p ∈ smallPrimes, (1 + bnd p) :=
    (prod_sdiff smallPrimes_subset).symm
  have hlow : ∏ p ∈ smallPrimes, (1 - bnd p) ≤ ∏ p ∈ smallPrimes, (1 + h p) := by
    refine prod_le_prod₀ (fun p hp => ?_) fun p _ => ?_
    · simp only [smallPrimes, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num [bnd]
    · linarith [neg_abs_le (h p), hh p]
  have hA : ∏ p ∈ smallPrimes, (1 - bnd p) = 3 / 4 * (15 / 16) * (35 / 36) * (99 / 100) *
      (143 / 144) := by
    simp only [smallPrimes, bnd]
    rw [prod_insert (by decide), prod_insert (by decide), prod_insert (by decide),
      prod_insert (by decide), prod_singleton]
    norm_num
  have hB : ∏ p ∈ smallPrimes, (1 + bnd p) = 5 / 4 * (17 / 16) * (37 / 36) * (101 / 100) *
      (145 / 144) := by
    simp only [smallPrimes, bnd]
    rw [prod_insert (by decide), prod_insert (by decide), prod_insert (by decide),
      prod_insert (by decide), prod_singleton]
    norm_num
  have htail := prod_tail_le
  rw [hsplit, hB] at hrest
  rw [hA] at hlow
  nlinarith

/-- **`𝔖_{r₀}(N) ≥ 3/5`** for every `N`. -/
theorem three_fifths_le_SS (N : ℕ) : 3 / 5 ≤ SS N :=
  three_fifths_le_sum (localFactor N) (abs_localFactor_le N)

end TwoPrimesSquare
