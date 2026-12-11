module

public import TwoPrimesSquare.CircleMethod.TBound.SupBound
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Numerical lemmas for the minor arcs

Everything is stated in terms of `ℓ = log N ≥ 82`, which holds for `N ≥ 10^36`.

* `mul_exp_neg_le`: `(ℓ + a) e^{-bℓ}` is nonincreasing once `b(ℓ + a) ≥ 1`. This turns each
  bound that must hold for all `ℓ ≥ 82` into a single evaluation at `ℓ = 82`.
* `sum_lin_geom_le`: `∑_{k<K} (A + B(k+1)) w^k ≤ (A(1 − w) + B)/(1 − w)²`.
* `num_gK`, `num_EA`, `num_EB`, `num_main`: the four numerical inequalities used in
  `minor_arc_estimate`.

Everything in this file is proved.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TwoPrimesSquare

open Finset

/-! ### Elementary constants -/

theorem exp_nat_ge (n : ℕ) : (2718 / 1000 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  have h : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith [show (2718 / 1000 : ℝ) ≤ 2.7182818283 by norm_num]
  exact pow_le_pow_left₀ (by norm_num) h n

theorem exp_nat_le (n : ℕ) : Real.exp n ≤ (27183 / 10000 : ℝ) ^ n := by
  rw [← Real.exp_one_pow]
  have h : Real.exp 1 ≤ 27183 / 10000 := by
    have := Real.exp_one_lt_d9
    linarith [show (2.7182818286 : ℝ) ≤ 27183 / 10000 by norm_num]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le h n

/-- `e^{-n} ≤ 1/c` when `c ≤ 2.718^n`. -/
theorem exp_neg_nat_le (n : ℕ) {c : ℝ} (hc : 0 < c) (h : c ≤ (2718 / 1000 : ℝ) ^ n) :
    Real.exp (-(n : ℝ)) ≤ 1 / c := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hc (h.trans (exp_nat_ge n))

theorem log_two_lt' : Real.log 2 < 6931471808 / 10000000000 :=
  lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)

theorem log_two_gt' : 6931471803 / 10000000000 < Real.log 2 :=
  lt_of_eq_of_lt (by norm_num) Real.log_two_gt_d9

theorem pi_lt' : Real.pi < 31416 / 10000 :=
  lt_of_lt_of_eq Real.pi_lt_d4 (by norm_num)

theorem log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

theorem log_four_lt : Real.log 4 < 13863 / 10000 := by
  rw [log_four_eq]
  linarith [log_two_lt']

theorem log_four_nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)

theorem log_eight_lt : Real.log 8 < 20795 / 10000 := by
  have h : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  rw [h]
  linarith [log_two_lt']

theorem log_eight_nonneg : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)

theorem sqrt_pi_lt : Real.sqrt Real.pi < 17725 / 10000 := by
  rw [Real.sqrt_lt' (by norm_num)]
  have := pi_lt'
  nlinarith

/-- `log 4 · √π / 2 ≤ 1.2287`. -/
theorem const_le : Real.log 4 * Real.sqrt Real.pi / 2 ≤ 12287 / 10000 := by
  have h : Real.log 4 * Real.sqrt Real.pi ≤ 13863 / 10000 * (17725 / 10000) :=
    mul_le_mul log_four_lt.le sqrt_pi_lt.le (Real.sqrt_nonneg _) (by norm_num)
  linarith

/-! ### Monotonicity and geometric sums -/

/-- `(ℓ + a) e^{-bℓ}` is nonincreasing on `ℓ ≥ ℓ₀` when `b(ℓ₀ + a) ≥ 1`. -/
theorem mul_exp_neg_le {a b ℓ₀ ℓ : ℝ} (ha : 0 ≤ ℓ₀ + a) (hb1 : 1 ≤ b * (ℓ₀ + a))
    (hℓ : ℓ₀ ≤ ℓ) : (ℓ + a) * Real.exp (-(b * ℓ)) ≤ (ℓ₀ + a) * Real.exp (-(b * ℓ₀)) := by
  have hsplit : Real.exp (-(b * ℓ₀)) = Real.exp (b * (ℓ - ℓ₀)) * Real.exp (-(b * ℓ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  have h1 := Real.add_one_le_exp (b * (ℓ - ℓ₀))
  have h2 : ℓ + a ≤ (ℓ₀ + a) * (b * (ℓ - ℓ₀) + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right hb1 (sub_nonneg.mpr hℓ)]
  have h3 : 0 < Real.exp (-(b * ℓ)) := Real.exp_pos _
  calc (ℓ + a) * Real.exp (-(b * ℓ))
      ≤ ((ℓ₀ + a) * (b * (ℓ - ℓ₀) + 1)) * Real.exp (-(b * ℓ)) :=
        mul_le_mul_of_nonneg_right h2 h3.le
    _ ≤ ((ℓ₀ + a) * Real.exp (b * (ℓ - ℓ₀))) * Real.exp (-(b * ℓ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 ha) h3.le
    _ = (ℓ₀ + a) * (Real.exp (b * (ℓ - ℓ₀)) * Real.exp (-(b * ℓ))) := by ring

theorem sum_lin_geom_eq (A B w : ℝ) (hw : w ≠ 1) (K : ℕ) :
    ∑ k ∈ range K, (A + B * ((k : ℝ) + 1)) * w ^ k =
      (A * (1 - w) + B) / (1 - w) ^ 2 -
        w ^ K * (A * (1 - w) + B + B * K * (1 - w)) / (1 - w) ^ 2 := by
  have h1 : (1 - w) ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih]
    field_simp
    push_cast
    ring

/-- `∑_{k<K} (A + B(k+1)) w^k ≤ (A(1 − w) + B)/(1 − w)²`. -/
theorem sum_lin_geom_le {A B w : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hw0 : 0 ≤ w) (hw1 : w < 1)
    (K : ℕ) :
    ∑ k ∈ range K, (A + B * ((k : ℝ) + 1)) * w ^ k ≤ (A * (1 - w) + B) / (1 - w) ^ 2 := by
  rw [sum_lin_geom_eq A B w hw1.ne K]
  have h1w : 0 ≤ 1 - w := by linarith
  have : 0 ≤ w ^ K * (A * (1 - w) + B + B * K * (1 - w)) / (1 - w) ^ 2 := by
    apply div_nonneg _ (sq_nonneg _)
    apply mul_nonneg (pow_nonneg hw0 K)
    exact add_nonneg (add_nonneg (mul_nonneg hA h1w) hB)
      (mul_nonneg (mul_nonneg hB (Nat.cast_nonneg K)) h1w)
  linarith

/-! ### The four numerical inequalities, for `ℓ ≥ 82` -/

/-- The top level of the grid. -/
theorem num_gK {ℓ : ℝ} (hℓ : 82 ≤ ℓ) :
    12287 / 10000 * ((ℓ + 20795 / 10000) * Real.exp (-(1 / 8 * ℓ))) * (41 / 80) ≤ 1 / 400 := by
  have h := mul_exp_neg_le (a := 20795 / 10000) (b := 1 / 8) (ℓ₀ := 82) (by norm_num)
    (by norm_num) hℓ
  have he : Real.exp (-(1 / 8 * 82 : ℝ)) ≤ 1 / 22000 :=
    le_trans (Real.exp_le_exp.mpr (by norm_num : -(1 / 8 * 82 : ℝ) ≤ -((10 : ℕ) : ℝ)))
      (exp_neg_nat_le 10 (c := 22000) (by norm_num) (by norm_num))
  have hY : (ℓ + 20795 / 10000) * Real.exp (-(1 / 8 * ℓ)) ≤ (82 + 20795 / 10000) * (1 / 22000) :=
    h.trans (mul_le_mul_of_nonneg_left he (by norm_num))
  linarith

/-- The residue-class error `E_A`. -/
theorem num_EA {ℓ : ℝ} (hℓ : 82 ≤ ℓ) :
    12287 / 10000 * ((ℓ + 20795 / 10000) * Real.exp (-(1 / 6 * ℓ))) * (1574 / 100) ≤
      1 / 250 := by
  have h := mul_exp_neg_le (a := 20795 / 10000) (b := 1 / 6) (ℓ₀ := 82) (by norm_num)
    (by norm_num) hℓ
  have he : Real.exp (-(1 / 6 * 82 : ℝ)) ≤ 1 / 440000 :=
    le_trans (Real.exp_le_exp.mpr (by norm_num : -(1 / 6 * 82 : ℝ) ≤ -((13 : ℕ) : ℝ)))
      (exp_neg_nat_le 13 (c := 440000) (by norm_num) (by norm_num))
  have hY : (ℓ + 20795 / 10000) * Real.exp (-(1 / 6 * ℓ)) ≤
      (82 + 20795 / 10000) * (1 / 440000) :=
    h.trans (mul_le_mul_of_nonneg_left he (by norm_num))
  linarith

/-- Weyl's error `E_B`, squared. -/
theorem num_EB {ℓ : ℝ} (hℓ : 82 ≤ ℓ) :
    (12287 / 10000 * (ℓ + 27 / 2) * (72832 / 10000)) ^ 2 *
      (134 / 100 * (ℓ + 27 / 2) * Real.exp (-(1 / 3 * ℓ))) ≤ 1 / 2500 := by
  have h := mul_exp_neg_le (a := 27 / 2) (b := 1 / 9) (ℓ₀ := 82) (by norm_num)
    (by norm_num) hℓ
  have he : Real.exp (-(1 / 9 * 82 : ℝ)) ≤ 1 / 8000 :=
    le_trans (Real.exp_le_exp.mpr (by norm_num : -(1 / 9 * 82 : ℝ) ≤ -((9 : ℕ) : ℝ)))
      (exp_neg_nat_le 9 (c := 8000) (by norm_num) (by norm_num))
  have hY1 : (ℓ + 27 / 2) * Real.exp (-(1 / 9 * ℓ)) ≤ (82 + 27 / 2) * (1 / 8000) :=
    h.trans (mul_le_mul_of_nonneg_left he (by norm_num))
  have hY0 : 0 ≤ (ℓ + 27 / 2) * Real.exp (-(1 / 9 * ℓ)) :=
    mul_nonneg (by linarith) (Real.exp_pos _).le
  have hexp : Real.exp (-(1 / 3 * ℓ)) =
      Real.exp (-(1 / 9 * ℓ)) * Real.exp (-(1 / 9 * ℓ)) * Real.exp (-(1 / 9 * ℓ)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hid : (12287 / 10000 * (ℓ + 27 / 2) * (72832 / 10000)) ^ 2 *
      (134 / 100 * (ℓ + 27 / 2) * Real.exp (-(1 / 3 * ℓ))) =
        (12287 / 10000 * (72832 / 10000)) ^ 2 * (134 / 100) *
          ((ℓ + 27 / 2) * Real.exp (-(1 / 9 * ℓ))) ^ 3 := by
    rw [hexp]; ring
  rw [hid]
  have hY3 := pow_le_pow_left₀ hY0 hY1 3
  calc (12287 / 10000 * (72832 / 10000)) ^ 2 * (134 / 100) *
        ((ℓ + 27 / 2) * Real.exp (-(1 / 9 * ℓ))) ^ 3
      ≤ (12287 / 10000 * (72832 / 10000)) ^ 2 * (134 / 100) *
          ((82 + 27 / 2) * (1 / 8000)) ^ 3 :=
        mul_le_mul_of_nonneg_left hY3 (by norm_num)
    _ ≤ 1 / 2500 := by norm_num

/-- The sum over the grid. -/
theorem num_main {ℓ : ℝ} (hℓ : 82 ≤ ℓ) :
    12287 / 10000 * (ℓ + 20795 / 10000) * (1658 / 100) ≤ 11 / 200 * 774 * (ℓ / 2) := by
  linarith

end TwoPrimesSquare
