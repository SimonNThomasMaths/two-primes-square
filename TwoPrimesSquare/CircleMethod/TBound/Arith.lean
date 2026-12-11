module

public import TwoPrimesSquare.CircleMethod.LocalFactors
public import TwoPrimesSquare.CircleMethod.Parseval
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Arithmetic inputs for the bound on `T`

* `exists_reduced_approx`: Dirichlet's approximation theorem with a reduced fraction:
  for `n ≥ 1` there are `1 ≤ q ≤ n` and `a` with `gcd(a, q) = 1` and
  `|qα - a| ≤ 1/(n + 1)`.
* `normSq_Gz_le`: for `gcd(a, q) = 1`, the quadratic Gauss sum `G(a,q) = ∑_{y<q} e(ay²/q)`
  satisfies `|G(a,q)|² ≤ 2q`, and `|G(a,q)|² ≤ q` for odd `q`.

The Gauss-sum bound comes from `|G|² = q ∑_{h < q, q | 2h} e(ah²/q)`, which follows by
shifting `y = z + h` and summing the geometric series over `z`.

Everything in this file is proved.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TwoPrimesSquare

open Finset ComplexConjugate

theorem e_intCast (j : ℤ) : e (j : ℝ) = 1 := by
  unfold e
  rw [show (2 * Real.pi * Complex.I * ((j : ℝ) : ℂ)) = (j : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I j

/-! ### Dirichlet's approximation theorem -/

/-- **Dirichlet**, with a reduced fraction. -/
theorem exists_reduced_approx (α : ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ (q : ℕ) (a : ℤ), 0 < q ∧ q ≤ n ∧ Int.gcd a q = 1 ∧
      |(q : ℝ) * α - a| ≤ 1 / ((n : ℝ) + 1) := by
  obtain ⟨j, k, hk0, hkn, hjk⟩ := Real.exists_int_int_abs_mul_sub_le α hn
  have hd : 0 < Int.gcd j k := Int.gcd_pos_of_ne_zero_right j hk0.ne'
  set d : ℤ := (Int.gcd j k : ℤ) with hd_def
  have hdpos : (0 : ℤ) < d := by rw [hd_def]; exact_mod_cast hd
  have hj : d * (j / d) = j := Int.mul_ediv_cancel' (Int.gcd_dvd_left j k)
  have hk : d * (k / d) = k := Int.mul_ediv_cancel' (Int.gcd_dvd_right j k)
  set k' := k / d
  set j' := j / d
  have hk'pos : 0 < k' := by
    by_contra h
    push Not at h
    have : d * k' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hdpos.le h
    omega
  have hk'le : k' ≤ k := by
    have : k' ≤ d * k' := le_mul_of_one_le_left hk'pos.le (by omega)
    omega
  have hcop : Int.gcd j' k' = 1 := Int.gcd_div_gcd_div_gcd hd
  refine ⟨k'.toNat, j', by omega, by omega, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg hk'pos.le]
    exact hcop
  · have hcast : ((k'.toNat : ℕ) : ℝ) = (k' : ℝ) := by
      rw [show ((k'.toNat : ℕ) : ℝ) = ((k'.toNat : ℤ) : ℝ) from rfl,
        Int.toNat_of_nonneg hk'pos.le]
    rw [hcast]
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos
    have hscale : |(k : ℝ) * α - j| = (d : ℝ) * |(k' : ℝ) * α - j'| := by
      rw [← hk, ← hj]
      push_cast
      rw [← abs_of_pos (show (0 : ℝ) < d by exact_mod_cast hdpos), ← abs_mul,
        abs_of_pos (show (0 : ℝ) < d by exact_mod_cast hdpos)]
      congr 1
      ring
    have h1 : |(k' : ℝ) * α - j'| ≤ (d : ℝ) * |(k' : ℝ) * α - j'| :=
      le_mul_of_one_le_left (abs_nonneg _) hdR
    linarith

/-! ### The quadratic Gauss sum -/

/-- `G(a, q) = ∑_{y < q} e(ay²/q)` for an integer `a`. -/
noncomputable def Gz (a : ℤ) (q : ℕ) : ℂ := ∑ y ∈ range q, e (((a * (y : ℤ) ^ 2 : ℤ) : ℝ) / q)

/-- `e(u/q)` depends only on `u` mod `q`. -/
theorem e_div_congr (q : ℕ) (hq : 0 < q) {u v : ℤ} (h : (q : ℤ) ∣ u - v) :
    e ((u : ℝ) / q) = e ((v : ℝ) / q) := by
  obtain ⟨k, hk⟩ := h
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have : (u : ℝ) / q = (v : ℝ) / q + (k : ℝ) := by
    have : (u : ℝ) = v + q * k := by exact_mod_cast (by linarith : u = v + q * k)
    rw [this]
    field_simp
  rw [this, e_add, e_intCast, mul_one]

/-- Shifting the summation variable modulo `q`. -/
theorem sum_range_shift (q : ℕ) (hq : 0 < q) (z : ℕ) (hz : z < q) (f : ℕ → ℂ)
    (hf : ∀ y y' : ℕ, y % q = y' % q → f y = f y') :
    ∑ y ∈ range q, f y = ∑ h ∈ range q, f (z + h) := by
  refine sum_nbij' (fun y => (y + (q - z)) % q) (fun h => (z + h) % q) ?_ ?_ ?_ ?_ ?_
  · intro y _
    exact mem_range.mpr (Nat.mod_lt _ hq)
  · intro h _
    exact mem_range.mpr (Nat.mod_lt _ hq)
  · intro y hy
    have hy' := mem_range.mp hy
    rw [Nat.add_mod_mod, show z + (y + (q - z)) = y + q by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hy']
  · intro h hh
    have hh' := mem_range.mp hh
    rw [Nat.mod_add_mod, show z + h + (q - z) = h + q by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hh']
  · intro y _
    apply hf
    rw [Nat.add_mod_mod, show z + (y + (q - z)) = y + q by omega, Nat.add_mod_right]

/-- `|G(a,q)|² = q ∑_{h < q, q | 2ah} e(ah²/q)`. -/
theorem Gz_mul_conj (a : ℤ) (q : ℕ) (hq : 0 < q) :
    Gz a q * conj (Gz a q) =
      q * ∑ h ∈ (range q).filter (fun h : ℕ => (q : ℤ) ∣ 2 * a * h),
        e (((a * (h : ℤ) ^ 2 : ℤ) : ℝ) / q) := by
  unfold Gz
  rw [map_sum, sum_mul_sum, sum_comm]
  -- for fixed `z`, shift `y = z + h`
  have hshift : ∀ z ∈ range q, ∑ y ∈ range q, e (((a * (y : ℤ) ^ 2 : ℤ) : ℝ) / q) *
      conj (e (((a * (z : ℤ) ^ 2 : ℤ) : ℝ) / q)) =
      ∑ h ∈ range q, e (((a * (h : ℤ) ^ 2 : ℤ) : ℝ) / q) *
        e ((((z : ℤ) * (2 * a * h) : ℤ) : ℝ) / q) := by
    intro z hz
    rw [sum_range_shift q hq z (mem_range.mp hz)]
    · refine sum_congr rfl fun h _ => ?_
      rw [conj_e, ← e_add, ← e_add]
      congr 1
      push_cast
      ring
    · intro y y' hyy
      congr 1
      apply e_div_congr q hq
      have : (q : ℤ) ∣ (y : ℤ) - y' := by
        rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, ← Int.natCast_emod, ← Int.natCast_emod, hyy,
          sub_self]
        rfl
      obtain ⟨k, hk⟩ := this
      refine ⟨a * k * (y + y'), ?_⟩
      have : (y : ℤ) ^ 2 - (y' : ℤ) ^ 2 = ((y : ℤ) - y') * (y + y') := by ring
      rw [← mul_sub, this, hk]
      ring
  rw [sum_congr rfl hshift, sum_comm]
  simp_rw [← mul_sum]
  simp_rw [sum_e_range q hq]
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  split_ifs <;> ring

/-- At most two `h < q` have `q | 2h`, and only `h = 0` when `q` is odd. -/
theorem card_filter_dvd_two_mul (q : ℕ) (_hq : 0 < q) :
    ((range q).filter (fun h : ℕ => q ∣ 2 * h)).card ≤ if Odd q then 1 else 2 := by
  have hsub : (range q).filter (fun h : ℕ => q ∣ 2 * h) ⊆ {0, q / 2} := by
    intro h hh
    simp only [mem_filter, mem_range] at hh
    obtain ⟨hlt, k, hk⟩ := hh
    have hk2 : k < 2 := by
      by_contra hc
      push Not at hc
      have : q * 2 ≤ q * k := Nat.mul_le_mul_left q hc
      omega
    interval_cases k
    · simp only [mem_insert, mem_singleton]
      left
      omega
    · simp only [mem_insert, mem_singleton]
      right
      omega
  split_ifs with hodd
  · have hsub' : (range q).filter (fun h : ℕ => q ∣ 2 * h) ⊆ {0} := by
      intro h hh
      have hh' := hh
      simp only [mem_filter, mem_range] at hh'
      obtain ⟨hlt, k, hk⟩ := hh'
      obtain ⟨m, hm⟩ := hodd
      have hk2 : k < 2 := by
        by_contra hc
        push Not at hc
        have : q * 2 ≤ q * k := Nat.mul_le_mul_left q hc
        omega
      interval_cases k
      · simp only [mem_singleton]
        omega
      · omega
    exact (card_le_card hsub').trans (by simp)
  · exact (card_le_card hsub).trans (card_insert_le _ _)

/-- **The Gauss-sum bound.** For `gcd(a, q) = 1`: `|G(a,q)|² ≤ 2q`, and `≤ q` for odd `q`. -/
theorem normSq_Gz_le (a : ℤ) (q : ℕ) (hq : 0 < q) (hcop : Int.gcd a q = 1) :
    ‖Gz a q‖ ^ 2 ≤ (if Odd q then 1 else 2) * q := by
  have h1 : ((‖Gz a q‖ ^ 2 : ℝ) : ℂ) = Gz a q * conj (Gz a q) := by
    rw [Complex.mul_conj']
    push_cast
    ring
  have hfilter : (range q).filter (fun h : ℕ => (q : ℤ) ∣ 2 * a * h) =
      (range q).filter (fun h : ℕ => q ∣ 2 * h) := by
    refine filter_congr fun h _ => ?_
    constructor
    · intro hd
      have hd' : (q : ℤ) ∣ a * (2 * h) := by
        rw [show a * (2 * (h : ℤ)) = 2 * a * h by ring]
        exact hd
      have : (q : ℤ) ∣ 2 * (h : ℤ) := by
        apply Int.dvd_of_dvd_mul_right_of_gcd_one hd'
        rw [Int.gcd_comm]
        exact_mod_cast hcop
      exact_mod_cast this
    · intro hd
      have : (q : ℤ) ∣ 2 * (h : ℤ) := by exact_mod_cast hd
      rw [show 2 * a * (h : ℤ) = a * (2 * h) by ring]
      exact Dvd.dvd.mul_left this a
  have hnorm : ‖Gz a q‖ ^ 2 = ‖Gz a q * conj (Gz a q)‖ := by
    rw [← h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [hnorm, Gz_mul_conj a q hq, hfilter, norm_mul, Complex.norm_natCast]
  have hsum : ‖∑ h ∈ (range q).filter (fun h : ℕ => q ∣ 2 * h),
      e (((a * (h : ℤ) ^ 2 : ℤ) : ℝ) / q)‖ ≤ ((range q).filter (fun h : ℕ => q ∣ 2 * h)).card := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_e]
  have hcard := card_filter_dvd_two_mul q hq
  have hcard' : (((range q).filter (fun h : ℕ => q ∣ 2 * h)).card : ℝ) ≤
      (if Odd q then 1 else 2 : ℝ) := by
    split_ifs at hcard ⊢ <;> exact_mod_cast hcard
  calc (q : ℝ) * ‖∑ h ∈ (range q).filter (fun h : ℕ => q ∣ 2 * h),
        e (((a * (h : ℤ) ^ 2 : ℤ) : ℝ) / q)‖
      ≤ q * (if Odd q then 1 else 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (hsum.trans hcard') (by positivity)
    _ = (if Odd q then 1 else 2) * q := by ring

end TwoPrimesSquare
