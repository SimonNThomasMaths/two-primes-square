module

public import TwoPrimesSquare.CircleMethod.TBound.ClassSum
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Module

/-!
# Weyl's inequality for `T`, with explicit constants

If `gcd(a, q) = 1` and `|α − a/q| ≤ 1/q²`, then
`‖T(α)‖ ≤ (1 + 2π) √(X + 2(2X/q + 1)(4X + q(1 + log q)))` (`norm_T_weyl`).

**Steps.**
* `norm_sum_e_le`: `|∑_{n=1}^{L} e(θn)| ≤ 1/(2‖θ‖)`, using `|e(θ) − 1| = 2|sin πθ| ≥ 4‖θ‖`.
* `block_sum_le` (Vinogradov's lemma): over any `q` consecutive `k`,
  `∑ min(Y, 1/(2‖kα‖)) ≤ 4Y + q(1 + log q)`. The points `kα` are, up to `1/q`, the
  points `(t + θ)/q`, with `t` running once through the residues mod `q`.
* `normSq_U_le`: Weyl differencing,
  `|∑_{n ≤ m} e(αn²)|² ≤ m + 2 ∑_{1 ≤ h < m} |∑_{n ≤ m−h} e(2hαn)|`.
* `norm_T_le_of_U`: partial summation removes the weight `ψ(m/X)`, at the cost of a factor
  `1 + 2π`.

Everything in this file is proved.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TwoPrimesSquare

open Finset

/-! ### Distance to the nearest integer -/

/-- `‖θ‖`, the distance from `θ` to the nearest integer. -/
noncomputable def dist1 (θ : ℝ) : ℝ := |θ - round θ|

theorem dist1_nonneg (θ : ℝ) : 0 ≤ dist1 θ := abs_nonneg _

theorem dist1_add_int (θ : ℝ) (n : ℤ) : dist1 (θ + n) = dist1 θ := by
  unfold dist1
  rw [round_add_intCast]
  push_cast
  ring_nf

theorem dist1_add_ge (θ y : ℝ) : dist1 θ - |y| ≤ dist1 (θ + y) := by
  unfold dist1
  have h1 := round_le θ (round (θ + y))
  have h2 : |θ - (round (θ + y) : ℝ)| ≤ |θ + y - round (θ + y)| + |y| := by
    calc |θ - (round (θ + y) : ℝ)| = |(θ + y - round (θ + y)) + (-y)| := by ring_nf
      _ ≤ |θ + y - round (θ + y)| + |-y| := abs_add_le _ _
      _ = |θ + y - round (θ + y)| + |y| := by rw [abs_neg]
  linarith

theorem min_le_dist1 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : min x (1 - x) ≤ dist1 x := by
  unfold dist1
  rcases le_or_gt (round x) 0 with hr | hr
  · have : (round x : ℝ) ≤ 0 := by exact_mod_cast hr
    rw [abs_of_nonneg (by linarith)]
    exact (min_le_left _ _).trans (by linarith)
  · have : (1 : ℝ) ≤ round x := by exact_mod_cast hr
    rw [abs_of_nonpos (by linarith)]
    exact (min_le_right _ _).trans (by linarith)

/-- `|sin πθ| ≥ 2‖θ‖`. -/
theorem two_dist1_le_abs_sin (θ : ℝ) : 2 * dist1 θ ≤ |Real.sin (Real.pi * θ)| := by
  have hpi := Real.pi_pos
  set y := θ - round θ with hy
  have hyh : |y| ≤ 1 / 2 := abs_sub_round θ
  have hsin : Real.sin (Real.pi * y) = (-1) ^ (round θ) * Real.sin (Real.pi * θ) := by
    rw [hy, show Real.pi * (θ - round θ) = Real.pi * θ - (round θ : ℝ) * Real.pi by ring,
      Real.sin_sub_int_mul_pi]
  have habs : |Real.sin (Real.pi * y)| = |Real.sin (Real.pi * θ)| := by
    rw [hsin, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [← habs]
  unfold dist1
  rw [← hy]
  -- `|sin(πy)| = sin(π|y|) ≥ 2|y|`
  have h1 : |Real.sin (Real.pi * y)| = Real.sin (Real.pi * |y|) := by
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [abs_of_nonneg h ▸ hyh]))]
    · rw [abs_of_neg h, show Real.pi * -y = -(Real.pi * y) by ring, Real.sin_neg]
      rw [abs_of_nonpos]
      have : 0 ≤ Real.sin (Real.pi * -y) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith [abs_of_neg h ▸ hyh])
      rw [show Real.pi * -y = -(Real.pi * y) by ring, Real.sin_neg] at this
      linarith
  rw [h1]
  have h2 := Real.mul_le_sin (x := Real.pi * |y|) (by positivity) (by nlinarith)
  have h3 : 2 / Real.pi * (Real.pi * |y|) = 2 * |y| := by field_simp
  linarith

/-! ### Geometric sums -/

theorem e_mul_nat (θ : ℝ) (k : ℕ) : e (θ * k) = e θ ^ k := by
  unfold e
  rw [← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem norm_e_sub_one (θ : ℝ) : ‖e θ - 1‖ = |2 * Real.sin (Real.pi * θ)| := by
  unfold e
  have := Complex.norm_exp_I_mul_ofReal_sub_one (2 * Real.pi * θ)
  rw [show (2 * Real.pi * θ) / 2 = Real.pi * θ by ring, Real.norm_eq_abs] at this
  rw [← this]
  congr 2
  push_cast
  ring_nf

/-- `|∑_{n=1}^{L} e(θn)| ≤ 1/(2‖θ‖)`. -/
theorem norm_sum_e_le (θ : ℝ) (L : ℕ) (hθ : 0 < dist1 θ) :
    ‖∑ n ∈ range L, e (θ * ((n + 1 : ℕ) : ℝ))‖ ≤ 1 / (2 * dist1 θ) := by
  set z := e θ with hz
  have hz1 : 4 * dist1 θ ≤ ‖z - 1‖ := by
    rw [hz, norm_e_sub_one, abs_mul, abs_two]
    linarith [two_dist1_le_abs_sin θ]
  have hzne : z ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hz1
    linarith
  have hnorm : ‖z‖ = 1 := norm_e θ
  simp_rw [e_mul_nat, ← hz, pow_succ, ← sum_mul, geom_sum_eq hzne]
  rw [norm_mul, norm_div, hnorm, mul_one]
  have hnum : ‖z ^ L - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, hnorm, one_pow, norm_one]
    norm_num
  have hden : 0 < ‖z - 1‖ := by linarith
  rw [div_le_div_iff₀ hden (by positivity)]
  nlinarith

/-- `min(Y, 1/(2d))`, read as `Y` when `d = 0`. -/
noncomputable def mY (Y d : ℝ) : ℝ := if d = 0 then Y else min Y (1 / (2 * d))

theorem mY_le (Y d : ℝ) : mY Y d ≤ Y := by
  unfold mY
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem mY_nonneg {Y d : ℝ} (hY : 0 ≤ Y) (hd : 0 ≤ d) : 0 ≤ mY Y d := by
  unfold mY
  split_ifs
  · exact hY
  · exact le_min hY (by positivity)

theorem mY_le_of_le {Y d c : ℝ} (hc : 0 < c) (hcd : c ≤ d) : mY Y d ≤ 1 / (2 * c) := by
  unfold mY
  rw [ite_eq_right (by linarith)]
  refine (min_le_right _ _).trans ?_
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- `|∑_{n=1}^{L} e(θn)| ≤ min(Y, 1/(2‖θ‖))` when `L ≤ Y`. -/
theorem norm_sum_e_le_mY (θ : ℝ) (L : ℕ) {Y : ℝ} (hL : (L : ℝ) ≤ Y) :
    ‖∑ n ∈ range L, e (θ * ((n + 1 : ℕ) : ℝ))‖ ≤ mY Y (dist1 θ) := by
  have htriv : ‖∑ n ∈ range L, e (θ * ((n + 1 : ℕ) : ℝ))‖ ≤ Y := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_e, sum_const, card_range, nsmul_eq_mul, mul_one]
    exact hL
  unfold mY
  split_ifs with h
  · exact htriv
  · exact le_min htriv (norm_sum_e_le θ L (lt_of_le_of_ne (dist1_nonneg θ) (Ne.symm h)))

/-! ### Vinogradov's lemma -/

/-- `∑_{2 ≤ v < n} 1/(v − 1) = H_{n−2}`. -/
theorem sum_inv_sub_one (n : ℕ) :
    ∑ v ∈ range n, (if 2 ≤ v then 1 / ((v : ℝ) - 1) else 0) = (harmonic (n - 2) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    split_ifs with h
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      rw [show k + 2 + 1 - 2 = k + 1 by omega, show k + 2 - 2 = k by omega, harmonic_succ]
      push_cast
      ring
    · rw [show n + 1 - 2 = n - 2 by omega]
      simp

theorem sum_G_le (q : ℕ) {Y : ℝ} (hY : 0 ≤ Y) :
    ∑ v ∈ range q, (if 2 ≤ v then (q : ℝ) / (2 * ((v : ℝ) - 1)) else Y) ≤
      2 * Y + q / 2 * (1 + Real.log q) := by
  have hsplit : ∀ v ∈ range q, (if 2 ≤ v then (q : ℝ) / (2 * ((v : ℝ) - 1)) else Y) =
      (if 2 ≤ v then 0 else Y) + q / 2 * (if 2 ≤ v then 1 / ((v : ℝ) - 1) else 0) := by
    intro v _
    split_ifs with h
    · have h2 : (2 : ℝ) ≤ v := by exact_mod_cast h
      have : (v : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    · ring
  rw [sum_congr rfl hsplit, sum_add_distrib, ← mul_sum, sum_inv_sub_one]
  have h1 : ∑ v ∈ range q, (if 2 ≤ v then (0 : ℝ) else Y) ≤ 2 * Y := by
    have : ∑ v ∈ range q, (if 2 ≤ v then (0 : ℝ) else Y) ≤
        ∑ v ∈ range 2, (if 2 ≤ v then (0 : ℝ) else Y) := by
      rcases le_or_gt q 2 with hq | hq
      · exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hq)
          fun v _ _ => by split_ifs <;> linarith
      · rw [← sum_range_add_sum_Ico _ hq.le]
        have : ∑ v ∈ Ico 2 q, (if 2 ≤ v then (0 : ℝ) else Y) = 0 :=
          sum_eq_zero fun v hv => by rw [ite_eq_left (mem_Ico.mp hv).1]
        linarith
    refine this.trans (le_of_eq ?_)
    simp [sum_range_succ]
    ring
  have h2 : (harmonic (q - 2) : ℝ) ≤ 1 + Real.log q := by
    refine (harmonic_le_one_add_log (q - 2)).trans ?_
    rcases Nat.lt_or_ge q 3 with hq | hq
    · have : q - 2 = 0 := by omega
      rw [this]
      simp only [Nat.cast_zero, Real.log_zero, add_zero, le_add_iff_nonneg_right]
      rcases Nat.eq_zero_or_pos q with h | h
      · simp [h]
      · exact Real.log_nonneg (by exact_mod_cast h)
    · have : ((q - 2 : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.sub_le q 2
      have h0 : (0 : ℝ) < (q - 2 : ℕ) := by exact_mod_cast (by omega : 0 < q - 2)
      linarith [Real.log_le_log h0 this]
  have h3 : (0 : ℝ) ≤ q / 2 := by positivity
  nlinarith

theorem Gf_nonneg (q : ℕ) {Y : ℝ} (hY : 0 ≤ Y) (v : ℕ) :
    0 ≤ (if 2 ≤ v then (q : ℝ) / (2 * ((v : ℝ) - 1)) else Y) := by
  split_ifs with h
  · have : (2 : ℝ) ≤ v := by exact_mod_cast h
    apply div_nonneg (by positivity)
    linarith
  · exact hY

/-- **Vinogradov's lemma** for one block of `q` consecutive `k`. -/
theorem block_sum_le (α : ℝ) (q : ℕ) (hq : 0 < q) (a : ℤ) (hcop : Int.gcd a q = 1)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {Y : ℝ} (hY : 0 ≤ Y) (k₀ : ℕ) :
    ∑ j ∈ range q, mY Y (dist1 (((k₀ + j + 1 : ℕ) : ℝ) * α)) ≤
      4 * Y + q * (1 + Real.log q) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  set c : ℝ := ((k₀ + 1 : ℕ) : ℝ) * α with hc
  set u : ℤ := ⌊(q : ℝ) * Int.fract c⌋ with hu
  set θ : ℝ := Int.fract ((q : ℝ) * Int.fract c) with hθ
  have hθ0 : 0 ≤ θ := Int.fract_nonneg _
  have hθ1 : θ < 1 := Int.fract_lt_one _
  have hqF : (q : ℝ) * Int.fract c = u + θ := (Int.floor_add_fract _).symm
  have hcF : c = ⌊c⌋ + Int.fract c := (Int.floor_add_fract c).symm
  set tn : ℕ → ℕ := fun j => ((u + j * a) % q).toNat with htn_def
  have htn : ∀ j : ℕ, ((tn j : ℕ) : ℤ) = (u + j * a) % q := fun j =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')
  have htnq : ∀ j, tn j < q := by
    intro j
    have h1 := Int.emod_lt_of_pos (u + j * a) hqZ
    have h2 := htn j
    omega
  -- the distance bound
  have hkey : ∀ j < q, (((min (tn j) (q - 1 - tn j) : ℕ) : ℝ) - 1) / q ≤
      dist1 (((k₀ + j + 1 : ℕ) : ℝ) * α) := by
    intro j hj
    set w : ℤ := (u + j * a) / q
    have hdiv : (q : ℤ) * w + (tn j : ℤ) = u + j * a := by
      rw [htn]; exact Int.mul_ediv_add_emod _ _
    have hdivR : (q : ℝ) * w + (tn j : ℝ) = u + j * a := by exact_mod_cast hdiv
    set x : ℝ := ((tn j : ℝ) + θ) / q with hx
    have hdecomp : ((k₀ + j + 1 : ℕ) : ℝ) * α =
        (x + ((⌊c⌋ + w : ℤ) : ℝ)) + j * (α - a / q) := by
      have hfr : Int.fract c = ((u : ℝ) + θ) / q := by
        rw [eq_div_iff hqR.ne']; linarith [hqF]
      have hw : ((tn j : ℝ) + θ) / q = ((u : ℝ) + θ) / q + j * a / q - w := by
        field_simp
        linarith [hdivR]
      have hL : ((k₀ + j + 1 : ℕ) : ℝ) * α = c + j * α := by
        rw [hc]; push_cast; ring
      rw [hL, hx, hw]
      push_cast
      linear_combination hcF + hfr
    rw [hdecomp]
    have h1 := dist1_add_ge (x + ((⌊c⌋ + w : ℤ) : ℝ)) (j * (α - a / q))
    rw [dist1_add_int] at h1
    have hjε : |(j : ℝ) * (α - a / q)| ≤ 1 / q := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
      have hj' : (j : ℝ) ≤ q := by exact_mod_cast hj.le
      calc (j : ℝ) * |α - a / q| ≤ q * (1 / (q : ℝ) ^ 2) :=
            mul_le_mul hj' hα (abs_nonneg _) hqR.le
        _ = 1 / q := by field_simp
    have htnR : (tn j : ℝ) + 1 ≤ q := by exact_mod_cast htnq j
    have hx0 : 0 ≤ x := by rw [hx]; positivity
    have hx1 : x ≤ 1 := by
      rw [hx, div_le_one hqR]
      linarith
    have h2 := min_le_dist1 hx0 hx1
    have htj := htnq j
    have hmin : (((min (tn j) (q - 1 - tn j) : ℕ) : ℝ)) / q ≤ min x (1 - x) := by
      rw [Nat.cast_min, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      rw [div_le_iff₀ hqR]
      have e1 : x * q = (tn j : ℝ) + θ := by rw [hx]; field_simp
      rcases le_total x (1 - x) with h | h
      · rw [min_eq_left h]
        rw [e1]
        exact (min_le_left _ _).trans (by linarith)
      · rw [min_eq_right h]
        have : (1 - x) * q = q - (tn j : ℝ) - θ := by rw [sub_mul, e1]; ring
        rw [this]
        exact (min_le_right _ _).trans (by linarith)
    have : (((min (tn j) (q - 1 - tn j) : ℕ) : ℝ) - 1) / q =
        (((min (tn j) (q - 1 - tn j) : ℕ) : ℝ)) / q - 1 / q := by ring
    rw [this]
    linarith
  -- each term against `G(min(t, q-1-t))`
  set Gf : ℕ → ℝ := fun v => if 2 ≤ v then (q : ℝ) / (2 * ((v : ℝ) - 1)) else Y with hGf
  have hterm : ∀ j ∈ range q, mY Y (dist1 (((k₀ + j + 1 : ℕ) : ℝ) * α)) ≤
      Gf (min (tn j) (q - 1 - tn j)) := by
    intro j hj
    have hj' := mem_range.mp hj
    simp only [hGf]
    split_ifs with h2
    · have hm : (2 : ℝ) ≤ ((min (tn j) (q - 1 - tn j) : ℕ) : ℝ) := by exact_mod_cast h2
      have hpos : 0 < (((min (tn j) (q - 1 - tn j) : ℕ) : ℝ) - 1) / q := by
        apply div_pos (by linarith) hqR
      refine (mY_le_of_le hpos (hkey j hj')).trans (le_of_eq ?_)
      field_simp
    · exact mY_le Y _
  -- injectivity of `j ↦ t_j`
  have hinj : Set.InjOn tn (range q : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i < q := by simpa using hi
    have hj' : j < q := by simpa using hj
    have h1 : (u + i * a) % q = (u + j * a) % q := by rw [← htn, ← htn, hij]
    have h2 : (q : ℤ) ∣ ((j : ℤ) - i) * a := by
      have := Int.ModEq.dvd (Int.ModEq.add_left_cancel' u h1)
      rw [show (j : ℤ) * a - i * a = ((j : ℤ) - i) * a by ring] at this
      exact this
    have h3 : (q : ℤ) ∣ (j : ℤ) - i := by
      apply Int.dvd_of_dvd_mul_left_of_gcd_one h2
      rw [Int.gcd_comm]
      exact_mod_cast hcop
    have h4 : |(j : ℤ) - i| < q := by
      rw [abs_lt]
      constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd h3 h4
    omega
  have hGf0 : ∀ v, 0 ≤ Gf v := fun v => Gf_nonneg q hY v
  calc ∑ j ∈ range q, mY Y (dist1 (((k₀ + j + 1 : ℕ) : ℝ) * α))
      ≤ ∑ j ∈ range q, Gf (min (tn j) (q - 1 - tn j)) := sum_le_sum hterm
    _ = ∑ v ∈ (range q).image tn, Gf (min v (q - 1 - v)) :=
        (sum_image (f := fun v => Gf (min v (q - 1 - v))) hinj).symm
    _ ≤ ∑ v ∈ range q, Gf (min v (q - 1 - v)) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => hGf0 _
        intro v hv
        obtain ⟨j, _, rfl⟩ := mem_image.mp hv
        exact mem_range.mpr (htnq j)
    _ ≤ ∑ v ∈ range q, (Gf v + Gf (q - 1 - v)) := by
        refine sum_le_sum fun v _ => ?_
        rcases le_total v (q - 1 - v) with h | h
        · rw [min_eq_left h]; linarith [hGf0 (q - 1 - v)]
        · rw [min_eq_right h]; linarith [hGf0 v]
    _ = 2 * ∑ v ∈ range q, Gf v := by
        rw [sum_add_distrib, sum_range_reflect Gf q]
        ring
    _ ≤ 2 * (2 * Y + q / 2 * (1 + Real.log q)) := by
        gcongr
        exact sum_G_le q hY
    _ = 4 * Y + q * (1 + Real.log q) := by ring

theorem sum_range_mul_eq (q n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range (q * n), f k = ∑ i ∈ range n, ∑ j ∈ range q, f (q * i + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

/-- **Vinogradov's lemma.** `∑_{k ≤ K} min(Y, 1/(2‖kα‖)) ≤ (K/q + 1)(4Y + q(1 + log q))`. -/
theorem sum_mY_le (α : ℝ) (q : ℕ) (hq : 0 < q) (a : ℤ) (hcop : Int.gcd a q = 1)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {Y : ℝ} (hY : 0 ≤ Y) (K : ℕ) :
    ∑ k ∈ range K, mY Y (dist1 (((k + 1 : ℕ) : ℝ) * α)) ≤
      ((K : ℝ) / q + 1) * (4 * Y + q * (1 + Real.log q)) := by
  set nb := K / q + 1 with hnb
  have hK : K ≤ q * nb := by
    rw [hnb, mul_add, mul_one]
    have := Nat.lt_div_mul_add (a := K) hq
    linarith [mul_comm q (K / q)]
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hblock : 0 ≤ 4 * Y + q * (1 + Real.log q) := by positivity
  have hnonneg : ∀ k, 0 ≤ mY Y (dist1 (((k + 1 : ℕ) : ℝ) * α)) :=
    fun k => mY_nonneg hY (dist1_nonneg _)
  calc ∑ k ∈ range K, mY Y (dist1 (((k + 1 : ℕ) : ℝ) * α))
      ≤ ∑ k ∈ range (q * nb), mY Y (dist1 (((k + 1 : ℕ) : ℝ) * α)) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hK) fun k _ _ => hnonneg k
    _ = ∑ i ∈ range nb, ∑ j ∈ range q, mY Y (dist1 (((q * i + j + 1 : ℕ) : ℝ) * α)) :=
        sum_range_mul_eq q nb _
    _ ≤ ∑ i ∈ range nb, (4 * Y + q * (1 + Real.log q)) :=
        sum_le_sum fun i _ => block_sum_le α q hq a hcop hα hY (q * i)
    _ = (nb : ℝ) * (4 * Y + q * (1 + Real.log q)) := by
        rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ ((K : ℝ) / q + 1) * (4 * Y + q * (1 + Real.log q)) := by
        apply mul_le_mul_of_nonneg_right _ hblock
        rw [hnb]
        push_cast
        linarith [Nat.cast_div_le (α := ℝ) (m := K) (n := q)]

/-! ### Weyl differencing -/

/-- Splitting a double sum into its diagonal and the pairs at distance `h ≥ 1`. -/
theorem sum_sq_split (m : ℕ) (F : ℕ → ℕ → ℂ) :
    ∑ n ∈ range m, ∑ n' ∈ range m, F n n' =
      ∑ n ∈ range m, F n n +
        ∑ h ∈ Ico 1 m, ∑ n' ∈ range (m - h), (F (n' + h) n' + F n' (n' + h)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlhs : ∑ n ∈ range (m + 1), ∑ n' ∈ range (m + 1), F n n' =
        ∑ n ∈ range m, ∑ n' ∈ range m, F n n' + ∑ n' ∈ range m, F m n' +
          ∑ n ∈ range m, F n m + F m m := by
      rw [sum_range_succ, sum_range_succ]
      simp_rw [sum_range_succ]
      rw [sum_add_distrib]
      ring
    have hinner : ∀ h ∈ Ico 1 (m + 1), ∑ n' ∈ range (m + 1 - h), (F (n' + h) n' + F n' (n' + h)) =
        ∑ n' ∈ range (m - h), (F (n' + h) n' + F n' (n' + h)) +
          (F m (m - h) + F (m - h) m) := by
      intro h hh
      have hh' := mem_Ico.mp hh
      rw [show m + 1 - h = (m - h) + 1 by omega, sum_range_succ,
        show m - h + h = m by omega]
    have hlast : ∑ h ∈ Ico 1 m, ∑ n' ∈ range (m - h), (F (n' + h) n' + F n' (n' + h)) =
        ∑ h ∈ Ico 1 (m + 1), ∑ n' ∈ range (m - h), (F (n' + h) n' + F n' (n' + h)) := by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm; simp
      · rw [sum_Ico_succ_top (by omega)]
        simp
    have hreflect : ∑ h ∈ Ico 1 (m + 1), (F m (m - h) + F (m - h) m) =
        ∑ n' ∈ range m, F m n' + ∑ n ∈ range m, F n m := by
      rw [sum_Ico_eq_sum_range, show m + 1 - 1 = m by omega, ← sum_add_distrib]
      rw [← sum_range_reflect (fun n' => F m n' + F n' m) m]
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.mp hk
      rw [show m - (1 + k) = m - 1 - k by omega]
    rw [hlhs, ih, sum_range_succ (fun n => F n n), sum_congr rfl hinner, sum_add_distrib,
      ← hlast, hreflect]
    ring

/-- `U(m) = ∑_{n=1}^{m} e(αn²)`. -/
noncomputable def Uw (α : ℝ) (m : ℕ) : ℂ := ∑ n ∈ range m, e (α * ((n + 1 : ℕ) : ℝ) ^ 2)

/-- **Weyl differencing.** -/
theorem normSq_U_le (α : ℝ) (m : ℕ) :
    ‖Uw α m‖ ^ 2 ≤ m + 2 * ∑ h ∈ Ico 1 m,
      ‖∑ n ∈ range (m - h), e ((2 * h * α) * ((n + 1 : ℕ) : ℝ))‖ := by
  set w : ℕ → ℂ := fun n => e (α * ((n + 1 : ℕ) : ℝ) ^ 2)
  have hsq : ((‖Uw α m‖ ^ 2 : ℝ) : ℂ) = ∑ n ∈ range m, ∑ n' ∈ range m,
      w n * (starRingEnd ℂ) (w n') := by
    rw [show ((‖Uw α m‖ ^ 2 : ℝ) : ℂ) = Uw α m * (starRingEnd ℂ) (Uw α m) by
      rw [Complex.mul_conj']; push_cast; ring]
    unfold Uw
    rw [map_sum, sum_mul_sum]
  rw [sum_sq_split] at hsq
  have hdiag : ∑ n ∈ range m, w n * (starRingEnd ℂ) (w n) = m := by
    have h1 : ∀ n, w n * (starRingEnd ℂ) (w n) = 1 := fun n => by
      simp only [w, Complex.mul_conj', norm_e]; simp
    simp [h1]
  have hoff : ∀ h ∈ Ico 1 m, ∀ n' ∈ range (m - h),
      w (n' + h) * (starRingEnd ℂ) (w n') =
        e (α * (h : ℝ) ^ 2) * e ((2 * h * α) * ((n' + 1 : ℕ) : ℝ)) := by
    intro h _ n' _
    simp only [w]
    rw [conj_e, ← e_add, ← e_add]
    congr 1
    push_cast
    ring
  have hnorm : ‖Uw α m‖ ^ 2 = ‖((‖Uw α m‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [hnorm, hsq, hdiag]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_natCast, mul_sum]
  refine add_le_add le_rfl ((norm_sum_le _ _).trans (sum_le_sum fun h hh => ?_))
  have hpair : ∑ n' ∈ range (m - h), (w (n' + h) * (starRingEnd ℂ) (w n') +
      w n' * (starRingEnd ℂ) (w (n' + h))) =
      e (α * (h : ℝ) ^ 2) * ∑ n' ∈ range (m - h), e ((2 * h * α) * ((n' + 1 : ℕ) : ℝ)) +
        (starRingEnd ℂ) (e (α * (h : ℝ) ^ 2) *
          ∑ n' ∈ range (m - h), e ((2 * h * α) * ((n' + 1 : ℕ) : ℝ))) := by
    rw [mul_sum, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n' hn' => ?_
    rw [hoff h hh n' hn']
    congr 1
    rw [← hoff h hh n' hn', map_mul, Complex.conj_conj, mul_comm]
  rw [hpair]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_conj, norm_mul, norm_e, one_mul]
  ring_nf
  exact le_rfl

/-! ### Partial summation -/

theorem abs_ψ_sub_le (s t : ℝ) : |ψ s - ψ t| ≤ 2 * Real.pi * |s - t| := by
  unfold ψ
  have h1 : Real.sin (Real.pi * s) ^ 2 - Real.sin (Real.pi * t) ^ 2 =
      (Real.sin (Real.pi * s) - Real.sin (Real.pi * t)) *
        (Real.sin (Real.pi * s) + Real.sin (Real.pi * t)) := by ring
  rw [h1, abs_mul]
  have h2 := Real.abs_sin_sub_sin_le (Real.pi * s) (Real.pi * t)
  have h3 : |Real.sin (Real.pi * s) + Real.sin (Real.pi * t)| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    linarith [Real.abs_sin_le_one (Real.pi * s), Real.abs_sin_le_one (Real.pi * t)]
  rw [show Real.pi * s - Real.pi * t = Real.pi * (s - t) by ring, abs_mul,
    abs_of_pos Real.pi_pos] at h2
  calc |Real.sin (Real.pi * s) - Real.sin (Real.pi * t)| *
        |Real.sin (Real.pi * s) + Real.sin (Real.pi * t)|
      ≤ (Real.pi * |s - t|) * 2 := mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
    _ = 2 * Real.pi * |s - t| := by ring

/-- **Partial summation.** If `|U(n)| ≤ B` for all `n ≤ ⌊√N⌋`, then `‖T(α)‖ ≤ (1 + 2π) B`. -/
theorem norm_T_le_of_U (N : ℕ) (hN : 0 < N) (α : ℝ) {B : ℝ}
    (hB : ∀ n ≤ Nat.sqrt N, ‖Uw α n‖ ≤ B) : ‖T N α‖ ≤ (1 + 2 * Real.pi) * B := by
  have hX : 0 < X N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  set M := Nat.sqrt N
  set f : ℕ → ℂ := fun i => ((ψ (((i + 1 : ℕ) : ℝ) / X N) : ℝ) : ℂ)
  set g : ℕ → ℂ := fun i => e (α * ((i + 1 : ℕ) : ℝ) ^ 2)
  have hT : T N α = ∑ i ∈ range M, f i • g i := by
    unfold T
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      show M + 1 - 1 = M by omega]
    refine sum_congr rfl fun i _ => ?_
    simp only [f, g, smul_eq_mul]
    rw [add_comm 1 i, mul_comm ((((i + 1 : ℕ)) : ℝ) ^ 2) α]
  rw [hT, sum_range_by_parts]
  have hG : ∀ n, ∑ i ∈ range n, g i = Uw α n := fun n => rfl
  simp_rw [hG]
  refine (norm_sub_le _ _).trans ?_
  have hf1 : ∀ i, ‖f i‖ ≤ 1 := by
    intro i
    simp only [f, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ψ_nonneg _)]
    exact ψ_le_one _
  have hfd : ∀ i, ‖f (i + 1) - f i‖ ≤ 2 * Real.pi / X N := by
    intro i
    simp only [f]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine (abs_ψ_sub_le _ _).trans (le_of_eq ?_)
    push_cast
    rw [show ((i : ℝ) + 1 + 1) / X N - ((i : ℝ) + 1) / X N = 1 / X N by ring,
      abs_of_pos (by positivity)]
    ring
  have h1 : ‖f (M - 1) • Uw α M‖ ≤ B := by
    rw [norm_smul]
    calc ‖f (M - 1)‖ * ‖Uw α M‖ ≤ 1 * B :=
          mul_le_mul (hf1 _) (hB M le_rfl) (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  have h2 : ‖∑ i ∈ range (M - 1), (f (i + 1) - f i) • Uw α (i + 1)‖ ≤
      (M - 1 : ℕ) * (2 * Real.pi / X N * B) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i ∈ range (M - 1), ‖(f (i + 1) - f i) • Uw α (i + 1)‖ ≤ 2 * Real.pi / X N * B := by
      intro i hi
      rw [norm_smul]
      exact mul_le_mul (hfd i) (hB _ (by have := mem_range.mp hi; omega)) (norm_nonneg _)
        (by positivity)
    refine (sum_le_sum this).trans ?_
    simp
  have hMX : ((M - 1 : ℕ) : ℝ) ≤ X N := by
    have := sqrt_le_X N
    have : ((M - 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.sub_le M 1
    linarith
  have h3 : ((M - 1 : ℕ) : ℝ) * (2 * Real.pi / X N * B) ≤ 2 * Real.pi * B := by
    rw [show ((M - 1 : ℕ) : ℝ) * (2 * Real.pi / X N * B) =
      (((M - 1 : ℕ) : ℝ) / X N) * (2 * Real.pi * B) by field_simp]
    have : ((M - 1 : ℕ) : ℝ) / X N ≤ 1 := by rw [div_le_one hX]; exact hMX
    calc (((M - 1 : ℕ) : ℝ) / X N) * (2 * Real.pi * B) ≤ 1 * (2 * Real.pi * B) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = 2 * Real.pi * B := one_mul _
  linarith

/-! ### Weyl's inequality -/

/-- **Weyl's inequality for `T`.** If `gcd(a, q) = 1` and `|α − a/q| ≤ 1/q²`, then
`‖T(α)‖ ≤ (1 + 2π) √(X + 2(2X/q + 1)(4X + q(1 + log q)))`. -/
theorem norm_T_weyl (N : ℕ) (hN : 0 < N) (α : ℝ) (q : ℕ) (hq : 0 < q) (a : ℤ)
    (hcop : Int.gcd a q = 1) (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖T N α‖ ≤ (1 + 2 * Real.pi) *
      Real.sqrt (X N + 2 * (2 * X N / q + 1) * (4 * X N + q * (1 + Real.log q))) := by
  have hX : 0 < X N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  set M := Nat.sqrt N
  have hMX := sqrt_le_X N
  apply norm_T_le_of_U N hN α
  intro n hn
  have hnX : (n : ℝ) ≤ X N := le_trans (by exact_mod_cast hn) hMX
  rw [← Real.sqrt_sq (norm_nonneg (Uw α n))]
  apply Real.sqrt_le_sqrt
  refine (normSq_U_le α n).trans ?_
  -- each inner geometric sum
  have hV : ∀ h ∈ Ico 1 n, ‖∑ k ∈ range (n - h), e ((2 * h * α) * ((k + 1 : ℕ) : ℝ))‖ ≤
      mY (X N) (dist1 ((((2 * h - 1 + 1 : ℕ) : ℝ)) * α)) := by
    intro h hh
    have hh' := mem_Ico.mp hh
    have hcast : (((2 * h - 1 + 1 : ℕ) : ℝ)) * α = 2 * h * α := by
      rw [show 2 * h - 1 + 1 = 2 * h by omega]
      push_cast
      ring
    rw [hcast]
    apply norm_sum_e_le_mY
    have : ((n - h : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n h
    linarith
  -- re-index `h ↦ 2h − 1` into `range (2M)`
  have hsum : ∑ h ∈ Ico 1 n, mY (X N) (dist1 ((((2 * h - 1 + 1 : ℕ) : ℝ)) * α)) ≤
      ∑ k ∈ range (2 * M), mY (X N) (dist1 (((k + 1 : ℕ) : ℝ) * α)) := by
    rw [← sum_image (f := fun k => mY (X N) (dist1 (((k + 1 : ℕ) : ℝ) * α)))
      (g := fun h => 2 * h - 1) (s := Ico 1 n) (fun x hx y hy hxy => by
        have := mem_Ico.mp hx; have := mem_Ico.mp hy; simp only at hxy; omega)]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => mY_nonneg hX.le (dist1_nonneg _)
    intro k hk
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hk
    have := mem_Ico.mp hh
    exact mem_range.mpr (by omega)
  have hblocks := sum_mY_le α q hq a hcop hα hX.le (2 * M)
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have h2M : ((2 * M : ℕ) : ℝ) / q ≤ 2 * X N / q := by
    apply div_le_div_of_nonneg_right _ hqR.le
    push_cast
    linarith
  have hfactor : 0 ≤ 4 * X N + q * (1 + Real.log q) := by positivity
  calc (n : ℝ) + 2 * ∑ h ∈ Ico 1 n,
        ‖∑ k ∈ range (n - h), e ((2 * h * α) * ((k + 1 : ℕ) : ℝ))‖
      ≤ X N + 2 * ∑ k ∈ range (2 * M), mY (X N) (dist1 (((k + 1 : ℕ) : ℝ) * α)) := by
        gcongr
        exact (sum_le_sum hV).trans hsum
    _ ≤ X N + 2 * ((((2 * M : ℕ) : ℝ)) / q + 1) * (4 * X N + q * (1 + Real.log q)) := by
        linarith
    _ ≤ X N + 2 * (2 * X N / q + 1) * (4 * X N + q * (1 + Real.log q)) := by
        gcongr

end TwoPrimesSquare
