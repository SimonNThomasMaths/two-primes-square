module

public import TwoPrimesSquare.CircleMethod.MajorArc.Defs

/-!
# A bound for the local factors `A_N(q)`

For odd `q ≤ r₀`, `|A_N(q)| q² ≤ 3326`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TwoPrimesSquare

theorem norm_A_mul_sq_le (N : ℕ) {q : ℕ} (hq : q ∈ Qo) : ‖A N q‖ * (q : ℝ) ^ 2 ≤ 3326 := by
  obtain ⟨ho, hq1, hq2⟩ := mem_Qo hq
  by_cases hsq : Squarefree q
  swap
  · rw [A_eq_zero_of_not_squarefree N q hsq, norm_zero, zero_mul]; norm_num
  rw [A_eq_prod_localFactor N q hsq ho, Complex.norm_real, Real.norm_eq_abs,
    Finset.abs_prod]
  have hqprod : (q : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
  have hp3 : ∀ p ∈ q.primeFactors, 3 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpq := Nat.dvd_of_mem_primeFactors hp
    have hpodd : Odd p := ho.of_dvd_nat hpq
    have := hpp.two_le
    rcases hpodd with ⟨k, hk⟩
    omega
  rw [hqprod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  have hfac : ∀ p ∈ q.primeFactors, |localFactor N p| * (p : ℝ) ^ 2 ≤ 9 / 4 := by
    intro p hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3 p hp
    have hl := abs_localFactor_le N p
    unfold bnd at hl
    have hpos : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
    calc |localFactor N p| * (p : ℝ) ^ 2 ≤ 1 / ((p : ℝ) - 1) ^ 2 * p ^ 2 :=
          mul_le_mul_of_nonneg_right hl (sq_nonneg _)
      _ ≤ 9 / 4 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos]
          nlinarith
  have hcard : q.primeFactors.card ≤ 10 := by
    by_contra h
    replace h := not_le.mp h
    have h1 : 3 ^ q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p :=
      Finset.pow_card_le_prod _ _ _ hp3
    rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
    have h2 : 3 ^ 11 ≤ 3 ^ q.primeFactors.card := Nat.pow_le_pow_right (by norm_num) h
    have h3 : 3 ^ 11 ≤ q := h2.trans h1
    norm_num at h3
    omega
  calc ∏ p ∈ q.primeFactors, |localFactor N p| * (p : ℝ) ^ 2
      ≤ ∏ _p ∈ q.primeFactors, (9 / 4 : ℝ) :=
        Finset.prod_le_prod₀ (fun p _ => by positivity) hfac
    _ = (9 / 4) ^ q.primeFactors.card := Finset.prod_const _
    _ ≤ (9 / 4) ^ 10 := pow_le_pow_right₀ (by norm_num) hcard
    _ ≤ 3326 := by norm_num

end TwoPrimesSquare
