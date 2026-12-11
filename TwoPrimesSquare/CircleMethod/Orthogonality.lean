module

public import TwoPrimesSquare.CircleMethod.Setup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Orthogonality and the split `R(N) = ∫_𝔐 F + ∫_𝔪 F`

`∫_0^1 e(kα) dα = [k = 0]` for integers `k`. Expanding `F = S² T e(-N·)` into a finite sum
of exponentials then gives `∫_{(0,1]} F = R(N)`. The major arcs are a countable union of
closed intervals, hence measurable, and `(0, 1]` splits into `𝔐` and `𝔪`.

Everything in this file is proved.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TwoPrimesSquare

open MeasureTheory

theorem e_add (a b : ℝ) : e (a + b) = e a * e b := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

@[fun_prop]
theorem continuous_e : Continuous e := by
  unfold e
  fun_prop

/-- `∫_{(0,1]} e(kα) dα = [k = 0]`. -/
theorem integral_e_int (k : ℤ) :
    ∫ α in Set.Ioc (0 : ℝ) 1, e (k * α) = if k = 0 then 1 else 0 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with hk
  · subst hk
    simp [e]
  · have hc : (2 * Real.pi * Complex.I * k : ℂ) ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      simp [hpi, hk', Complex.I_ne_zero]
    have hfun : (fun α : ℝ => e (k * α)) =
        fun α : ℝ => Complex.exp ((2 * Real.pi * Complex.I * k) * α) := by
      funext α
      unfold e
      congr 1
      push_cast
      ring
    rw [hfun, integral_exp_mul_complex hc]
    have h1 : Complex.exp ((2 * Real.pi * Complex.I * k) * ((1 : ℝ) : ℂ)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I k
      rw [← this]
      congr 1
      push_cast
      ring
    rw [h1]
    simp

/-- The exponent of a term of `F`. -/
def expo (N p q m : ℕ) : ℤ := ((p + q + m ^ 2 : ℕ) : ℤ) - N

/-- The coefficient of a term of `F`. -/
noncomputable def coef (N p q m : ℕ) : ℝ := w N p * w N q * ψ (m / X N)

theorem F_eq_sum (N : ℕ) (α : ℝ) :
    F N α = ∑ p ∈ P N, ∑ q ∈ P N, ∑ m ∈ Finset.Icc 1 (Nat.sqrt N),
      (coef N p q m : ℂ) * e (expo N p q m * α) := by
  unfold F S T
  rw [sq, Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun m _ => ?_
  have hexp : (expo N p q m : ℝ) * α =
      (p : ℝ) * α + (q : ℝ) * α + (m : ℝ) ^ 2 * α + -((N : ℝ) * α) := by
    unfold expo
    push_cast
    ring
  rw [hexp, e_add, e_add, e_add]
  unfold coef
  push_cast
  ring

@[fun_prop]
theorem continuous_F (N : ℕ) : Continuous (F N) := by
  unfold F S T
  fun_prop

/-- `R(N)` with the sums in the order `p, q, m`. -/
theorem R_eq_sum (N : ℕ) : R N = ∑ p ∈ P N, ∑ q ∈ P N, ∑ m ∈ Finset.Icc 1 (Nat.sqrt N),
    if p + q + m ^ 2 = N then coef N p q m else 0 := by
  unfold R coef
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]

/-- `∫_{(0,1]} F = R(N)`. -/
theorem integral_F (N : ℕ) : ∫ α in Set.Ioc (0 : ℝ) 1, F N α = (R N : ℂ) := by
  have hint : ∀ (k : ℤ) (c : ℂ),
      Integrable (fun α : ℝ => c * e (k * α)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    intro k c
    exact (Continuous.integrableOn_Ioc (by fun_prop))
  simp_rw [F_eq_sum]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
    integrable_finsetSum _ fun m _ => hint _ _]
  simp_rw [integral_finsetSum _ fun q _ => integrable_finsetSum _ fun m _ => hint _ _]
  simp_rw [integral_finsetSum _ fun m _ => hint _ _]
  simp_rw [integral_const_mul, integral_e_int]
  rw [R_eq_sum]
  push_cast
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun m _ => ?_
  have hiff : expo N p q m = 0 ↔ p + q + m ^ 2 = N := by
    unfold expo
    omega
  by_cases h : p + q + m ^ 2 = N
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

/-- Helfgott's major arcs are measurable: a countable union of closed intervals. -/
theorem measurableSet_majorArcs (δ r y : ℝ) : MeasurableSet (majorArcs δ r y) := by
  unfold majorArcs
  refine Measurable.setOf (Measurable.exists fun q => Measurable.exists fun a => ?_)
  refine measurable_const.and (measurable_const.and (Measurable.or ?_ ?_))
  · refine measurable_const.and (measurable_const.and ?_)
    exact measurableSet_setOfPred.mp
      (measurableSet_le (by fun_prop : Measurable fun α : ℝ => |α - (a : ℝ) / q|)
        measurable_const)
  · refine measurable_const.and (measurable_const.and ?_)
    exact measurableSet_setOfPred.mp
      (measurableSet_le (by fun_prop : Measurable fun α : ℝ => |α - (a : ℝ) / q|)
        measurable_const)

/-- **The split.** `R(N) = ∫_𝔐 F + ∫_𝔪 F`. -/
theorem R_eq_major_add_minor (N : ℕ) : (R N : ℂ) = Imaj N + Imin N := by
  rw [← integral_F]
  unfold Imaj Imin major minor
  rw [Set.inter_comm]
  exact (integral_inter_add_sdiff (measurableSet_majorArcs _ _ _)
    (Continuous.integrableOn_Ioc (continuous_F N))).symm

end TwoPrimesSquare
