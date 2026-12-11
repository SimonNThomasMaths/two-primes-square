module

public import TwoPrimesSquare.CircleMethod.MajorArc.Defs

/-!
# `T` on the major arcs
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TwoPrimesSquare

theorem T_approx {N : ℕ} (hN : 10 ^ 36 ≤ N) {q : ℕ} (hq : q ∈ Qset) (a : ℕ) {β : ℝ}
    (hβ : |β| ≤ Lq N q) :
    ‖T N ((a : ℝ) / q + β) - G a q / q * ((X N : ℂ) * Fk (β * N))‖ ≤ 3 * 10 ^ 7 := by
  obtain ⟨hq1, hq3⟩ := mem_Qset hq
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNR' : (10 : ℝ) ^ 36 ≤ N := by exact_mod_cast hN
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq3' : (q : ℝ) ≤ 300000 := by exact_mod_cast hq3
  have hX2 : X N ^ 2 = N := by unfold X; exact Real.sq_sqrt hNR.le
  have hX18 : (10 : ℝ) ^ 18 ≤ X N := by
    unfold X
    rw [Real.le_sqrt (by positivity) hNR.le]
    calc ((10 : ℝ) ^ 18) ^ 2 = (10 : ℝ) ^ 36 := by norm_num
      _ ≤ (N : ℝ) := hNR'
  have hX0 : 0 < X N := lt_of_lt_of_le (by positivity) hX18
  have hqM : q ≤ Nat.sqrt N := by
    rw [Nat.le_sqrt]
    calc q * q ≤ 300000 * 300000 := Nat.mul_le_mul hq3 hq3
      _ ≤ 10 ^ 36 := by norm_num
      _ ≤ N := hN
  have hmain := norm_T_sub_main_le N hN0 q hq1 hqM (a : ℤ) β
  have hG : Gz (a : ℤ) q = G a q := by
    unfold Gz G
    refine Finset.sum_congr rfl fun y _ => ?_
    exact congrArg (fun t : ℝ => e (t / q)) (by push_cast; ring)
  rw [Int.cast_natCast, hG] at hmain
  refine hmain.trans ?_
  have hxN : x N = 4 * N / 7 := by unfold x nu; ring
  have hqb : (q : ℝ) * |β| ≤ 2100000 / N := by
    have hL := Lq_le hN0 hq1
    calc (q : ℝ) * |β| ≤ q * (1200000 / (q * x N)) :=
          mul_le_mul_of_nonneg_left (hβ.trans hL) hq0.le
      _ = 2100000 / N := by rw [hxN]; field_simp; ring
  have hπ := pi_lt'
  have hπ0 := Real.pi_pos
  have hqX : (q : ℝ) ≤ X N / 10 ^ 12 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hr : (X N + q) / X N ≤ 1 + 1 / 10 ^ 12 := by
    rw [div_le_iff₀ hX0]; nlinarith
  have hr2 : (X N + q) ^ 2 ≤ (1 + 1 / 10 ^ 12) ^ 2 * N := by
    rw [← hX2, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ hX0] at hr
    linarith
  have hid : (q : ℝ) * ((X N + q) * (Real.pi / X N + 4 * Real.pi * |β| * (X N + q)) +
      2 * Real.pi ^ 2 * q ^ 2 / X N ^ 2) =
        Real.pi * q * ((X N + q) / X N) + 4 * Real.pi * (q * |β|) * (X N + q) ^ 2 +
          2 * Real.pi ^ 2 * q ^ 3 / X N ^ 2 := by
    field_simp
  rw [hid]
  have t1 : Real.pi * q * ((X N + q) / X N) ≤ 31416 / 10000 * 300000 * (1 + 1 / 10 ^ 12) :=
    mul_le_mul (mul_le_mul hπ.le hq3' hq0.le (by norm_num)) hr (by positivity) (by norm_num)
  have t2 : 4 * Real.pi * (q * |β|) * (X N + q) ^ 2 ≤
      4 * (31416 / 10000) * 2100000 * (1 + 1 / 10 ^ 12) ^ 2 := by
    have h1 : 4 * Real.pi * (q * |β|) ≤ 4 * (31416 / 10000) * (2100000 / N) :=
      mul_le_mul (by linarith) hqb (by positivity) (by positivity)
    calc 4 * Real.pi * (q * |β|) * (X N + q) ^ 2
        ≤ 4 * (31416 / 10000) * (2100000 / N) * ((1 + 1 / 10 ^ 12) ^ 2 * N) :=
          mul_le_mul h1 hr2 (by positivity) (by positivity)
      _ = 4 * (31416 / 10000) * 2100000 * (1 + 1 / 10 ^ 12) ^ 2 := by field_simp
  have t3 : 2 * Real.pi ^ 2 * q ^ 3 / X N ^ 2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    have h1 : Real.pi ^ 2 ≤ 10 := by nlinarith
    have h2 : (q : ℝ) ^ 3 ≤ 300000 ^ 3 := pow_le_pow_left₀ hq0.le hq3' 3
    have h3 : (10 : ℝ) ^ 36 ≤ X N ^ 2 := by rw [hX2]; exact hNR'
    have h4 : 2 * Real.pi ^ 2 * q ^ 3 ≤ 2 * 10 * 300000 ^ 3 :=
      mul_le_mul (by linarith) h2 (by positivity) (by norm_num)
    linarith
  linarith

end TwoPrimesSquare
