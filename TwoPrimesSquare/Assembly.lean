module

public import TwoPrimesSquare.SquareAbsorption
public import TwoPrimesSquare.CircleMethod.MajorArcs
public import TwoPrimesSquare.CircleMethod.MinorArcs

/-!
# Assembly

For `N ≥ 10^36`:
`R(N) = Re ∫_𝔐 F + Re ∫_𝔪 F ≥ 𝔖 x X j - x X/100 - x X/10 ≥ (3/5 · 1/4 - 11/100) x X > 0`.

Both analytic lemmas, `major_arc_estimate` and `minor_arc_estimate`, are proved.
-/

set_option autoImplicit false

@[expose] public section

namespace TwoPrimesSquare

/-- **Every `N ≥ 10^36` is `p + q + m²`**, given the two analytic inputs. -/
theorem isTwoPrimesSq_of_large (hMaj : HelfgottMajorArcsStatement)
    (hLS : HelfgottLargeSieveStatement) (N : ℕ) (hN : 10 ^ 36 ≤ N) : IsTwoPrimesSq N := by
  have hN0 : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hpos := xX_pos hN0
  apply isTwoPrimesSq_of_R_pos
  have hsplit : R N = (Imaj N).re + (Imin N).re := by
    simpa using congrArg Complex.re (R_eq_major_add_minor N)
  have hmaj := abs_le.mp (major_arc_estimate hMaj hN)
  have hmin := abs_le.mp ((Complex.abs_re_le_norm (Imin N)).trans (minor_arc_estimate hLS hN))
  have hprod : 3 / 5 * (1 / 4) ≤ SS N * jnu :=
    mul_le_mul (three_fifths_le_SS N) one_fourth_le_jnu (by norm_num)
      (le_trans (by norm_num) (three_fifths_le_SS N))
  have hmain := mul_le_mul_of_nonneg_right hprod hpos.le
  rw [hsplit]
  have heq : SS N * (x N * X N * jnu) = SS N * jnu * (x N * X N) := by ring
  rw [heq] at hmaj
  linarith [hmaj.1, hmin.1]

/-- **Every `n ≥ 5`, and no smaller `n`, is `p + q + m²`**, given the Goldbach verification
and the two analytic inputs. -/
theorem isTwoPrimesSq_iff (hG : GoldbachUpTo (4 * 10 ^ 18))
    (hMaj : HelfgottMajorArcsStatement) (hLS : HelfgottLargeSieveStatement) (n : ℕ) :
    IsTwoPrimesSq n ↔ 5 ≤ n := by
  refine ⟨five_le_of_isTwoPrimesSq, fun h5 => ?_⟩
  by_cases hbig : 10 ^ 36 ≤ n
  · exact isTwoPrimesSq_of_large hMaj hLS n hbig
  · exact isTwoPrimesSq_of_small hG n h5 (by omega)

end TwoPrimesSquare
