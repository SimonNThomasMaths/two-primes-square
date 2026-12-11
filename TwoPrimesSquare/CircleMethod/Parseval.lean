module

public import TwoPrimesSquare.CircleMethod.Orthogonality
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Positivity

/-!
# Parseval for `S` and the trivial bound for `T`

* `integral_norm_sq_S`: `∫_0^1 |S|² = ∑_p (log p · η(p/x))²`;
* `norm_T_le`: `‖T(α)‖ ≤ X = √N`.

Everything in this file is proved.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TwoPrimesSquare

open MeasureTheory ComplexConjugate

theorem norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  have : (2 * Real.pi * Complex.I * t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem conj_e (t : ℝ) : conj (e t) = e (-t) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

/-- **Parseval.** `∫_0^1 |S|² = ∑_p (log p · η(p/x))²`. -/
theorem integral_norm_sq_S (N : ℕ) :
    ∫ α in Set.Ioc (0 : ℝ) 1, ‖S N α‖ ^ 2 = ∑ p ∈ P N, w N p ^ 2 := by
  have hpt : ∀ α : ℝ, ((‖S N α‖ ^ 2 : ℝ) : ℂ) = ∑ p ∈ P N, ∑ q ∈ P N,
      ((w N p * w N q : ℝ) : ℂ) * e (((p : ℤ) - q : ℤ) * α) := by
    intro α
    push_cast
    rw [← Complex.mul_conj']
    unfold S
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, Complex.conj_ofReal, conj_e]
    have : ((p : ℝ) - q) * α = (p : ℝ) * α + -((q : ℝ) * α) := by ring
    rw [this, e_add]
    ring
  have hint : ∀ (k : ℤ) (c : ℂ),
      Integrable (fun α : ℝ => c * e (k * α)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    intro k c
    exact (Continuous.integrableOn_Ioc (by fun_prop))
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hint _ _]
  simp_rw [integral_finsetSum _ fun q _ => hint _ _]
  simp_rw [integral_const_mul, integral_e_int]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single p]
  · simp [sq]
  · intro q _ hqp
    have : (p : ℤ) - q ≠ 0 := by omega
    simp [this]
  · intro hp
    exact absurd ‹p ∈ P N› hp

/-- The trivial bound `‖T(α)‖ ≤ X = √N`. -/
theorem norm_T_le (N : ℕ) (α : ℝ) : ‖T N α‖ ≤ X N := by
  unfold T
  calc ‖∑ m ∈ Finset.Icc 1 (Nat.sqrt N), ((ψ (m / X N) : ℝ) : ℂ) * e ((m : ℝ) ^ 2 * α)‖
      ≤ ∑ m ∈ Finset.Icc 1 (Nat.sqrt N), ‖((ψ (m / X N) : ℝ) : ℂ) * e ((m : ℝ) ^ 2 * α)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 (Nat.sqrt N), (1 : ℝ) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
        unfold ψ
        rw [abs_of_nonneg (sq_nonneg _)]
        exact Real.sin_sq_le_one _
    _ = Nat.sqrt N := by simp
    _ ≤ X N := by
        unfold X
        rw [Real.le_sqrt (by positivity) (by positivity)]
        exact_mod_cast Nat.sqrt_le' N

end TwoPrimesSquare
