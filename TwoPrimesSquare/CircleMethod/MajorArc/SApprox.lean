module

public import TwoPrimesSquare.CircleMethod.MajorArc.Characters
public import TwoPrimesSquare.CircleMethod.MajorArc.PrimeTail
import Mathlib.Algebra.Order.Chebyshev

/-!
# `S` on the major arcs

For `q ∈ Qset`, `|β| ≤ L_q` and `E(a) = S(a/q + β) − (μ(q)/φ(q)) S₀(β)`:
`∑_a |E(a)| ≤ φ(q) εS x` and `∑_a |E(a)|² ≤ 2 φ(q) (εS x)²`, with `εS = 10^{-12}`.

**Proof.**
1. For `p ∈ P(N)` (so `p > √x > q`, `p ∤ q`), expand `e(pa/q)` in characters
   (`e_eq_sum_char`): `S(a/q + β) = φ⁻¹ ∑_χ χ(a) g(χ) S_χ(β)` with
   `S_χ(β) = ∑_{p ∈ P(N)} χ(p) log p η(p/x) e(pβ)`. Since `χ(a) = 1` for `χ = 1` and
   `g(1) = μ(q)`, `E(a) = φ⁻¹ ∑_χ χ(a) g(χ) ε_χ` with `ε_χ = S_χ − [χ = 1] S₀`.
2. Let `χ*` be the primitive character inducing `χ`, of conductor `q* ≤ q`. On `P(N)`,
   `χ = χ*`; so `S_χ` differs from Helfgott's full sum over `n ≥ 1` with `χ*` by at most
   `B(N) = ∑_{n ∉ P(N)} Λ(n) η(n/x) ≤ x/10^14` (`Bsum_le`). Helfgott's theorem
   (`HelfgottMajorArcsStatement`, with `δ = βx`, `|δ| ≤ 1.2·10^6/q ≤ 4r/q*`) gives
   `|ε_χ| ≤ D = B + 5.281·10^{-22} x + 650512 √x ≤ εS x`. The main term is present exactly
   when `q* = 1`, i.e. `χ = 1`.
3. Orthogonality over `a` and `∑_χ |g(χ)|² = φ²` give
   `∑_a |E(a)|² = φ⁻¹ ∑_χ |g(χ)|² |ε_χ|² ≤ φ D²`; Cauchy–Schwarz gives `∑_a |E(a)| ≤ φ D`.

Everything in this file is proved, from `HelfgottMajorArcsStatement`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TwoPrimesSquare

open Finset ComplexConjugate ArithmeticFunction

open scoped Classical

/-- The relative error of `S` on the major arcs. -/
noncomputable def εS : ℝ := 1 / 10 ^ 12

/-- `S_χ(β) = ∑_{p ∈ P(N)} χ(p) log p η(p/x) e(pβ)`. -/
noncomputable def SP (N q : ℕ) (β : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ p ∈ P N, χ p * ((w N p : ℂ) * e (p * β))

theorem mem_P {N n : ℕ} : n ∈ P N ↔ n < 8 * N + 1 ∧ n.Prime ∧ Real.sqrt (x N) < n := by
  simp [P]

theorem x_eq {N : ℕ} : x N = 4 * N / 7 := by unfold x nu; ring

theorem sqrt_x_ge {N : ℕ} (hN : 10 ^ 36 ≤ N) : (75 : ℝ) * 10 ^ 16 ≤ Real.sqrt (x N) := by
  have hNr : (10 : ℝ) ^ 36 ≤ N := by exact_mod_cast hN
  rw [Real.le_sqrt (by positivity) (by rw [x_eq]; positivity), x_eq]
  nlinarith

theorem coprime_of_mem_P {N q : ℕ} (hN : 10 ^ 36 ≤ N) (hq : 1 ≤ q) (hq' : q ≤ 300000) {p : ℕ}
    (hp : p ∈ P N) : p.Coprime q := by
  obtain ⟨-, hpp, hpx⟩ := mem_P.mp hp
  rw [Nat.Prime.coprime_iff_not_dvd hpp]
  intro hd
  have hle : p ≤ 300000 := (Nat.le_of_dvd (by omega) hd).trans hq'
  have hle' : (p : ℝ) ≤ 300000 := by exact_mod_cast hle
  linarith [sqrt_x_ge hN]

theorem w_eq_lam {N p : ℕ} (hp : p.Prime) : w N p = lam N p := by
  unfold w lam
  rw [vonMangoldt_apply_prime hp]

/-- **Step 2.** Each `ε_χ` is at most `D = B + 5.281·10^{-22} x + 650512 √x`. -/
theorem norm_SP_sub_le (hMaj : HelfgottMajorArcsStatement) {N : ℕ} (hN : 10 ^ 36 ≤ N) {q : ℕ}
    [NeZero q] (hq : q ≤ 300000) {β : ℝ} (hβ : |β| ≤ Lq N q) (χ : DirichletCharacter ℂ q) :
    ‖SP N q β χ - (if χ = 1 then S0 N β else 0)‖ ≤
      Bsum N + x N * (5281 / 10 ^ 25) + 650512 * Real.sqrt (x N) := by
  have hN0 : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hx := x_pos hN0
  have hNr : (10 : ℝ) ^ 36 ≤ N := by exact_mod_cast hN
  set ψ := χ.primitiveCharacter with hψ
  have hqs0 : χ.conductor ≠ 0 := χ.conductor_ne_zero
  have hqs_le : χ.conductor ≤ q := Nat.le_of_dvd (by omega) χ.conductor_dvd_level
  set cl : ℕ → ℂ := fun n => (lam N n : ℂ) * e (β * n) with hcl
  have hcln : ∀ n : ℕ, ‖ψ n * cl n‖ ≤ lam N n := by
    intro n
    simp only [hcl, norm_mul, Complex.norm_of_nonneg (lam_nonneg N n), norm_e, mul_one]
    exact mul_le_of_le_one_left (lam_nonneg N n) (DirichletCharacter.norm_le_one ψ _)
  have hsumm : Summable (fun n : ℕ => ψ n * cl n) := (summable_lam hN0).of_norm_bounded hcln
  -- Helfgott's theorem for `ψ`
  have hxbig : (10 : ℝ) ^ 8 ≤ x N := by rw [x_eq]; nlinarith
  have hδ : |β * x N| ≤ 4 * 300000 / (χ.conductor : ℝ) := by
    rw [abs_mul, abs_of_pos hx]
    have h1 : |β| * x N ≤ 1200000 / q := by
      calc |β| * x N ≤ Lq N q * x N := mul_le_mul_of_nonneg_right hβ hx.le
        _ ≤ 1200000 / (q * x N) * x N := mul_le_mul_of_nonneg_right (Lq_le hN0 hq1) hx.le
        _ = 1200000 / q := by field_simp
    refine h1.trans ?_
    rw [show (4 : ℝ) * 300000 = 1200000 by norm_num]
    apply div_le_div_of_nonneg_left (by norm_num)
    · exact_mod_cast Nat.pos_of_ne_zero hqs0
    · exact_mod_cast hqs_le
  have H := hMaj (x N) hxbig χ.conductor (Nat.pos_of_ne_zero hqs0) (hqs_le.trans hq) ψ
    χ.primitiveCharacter_isPrimitive (β * x N) hδ
  have hsum : (∑' n : ℕ, (vonMangoldt n : ℂ) * ψ (n : ZMod χ.conductor) *
      e (β * x N * n / x N) * (Real.exp (-(n / x N) ^ 2 / 2) : ℂ)) = ∑' n : ℕ, ψ n * cl n := by
    congr 1
    funext n
    simp only [hcl, lam, η]
    rw [show β * x N * n / x N = β * n by field_simp]
    push_cast
    ring
  have hmain : (if χ.conductor = 1 then
      (x N : ℂ) * ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t ^ 2 / 2) : ℂ) * e (β * x N * t)
      else 0) = if χ = 1 then S0 N β else 0 := by
    by_cases h : χ = 1
    · rw [ite_eq_left (χ.eq_one_iff_conductor_eq_one.mp h), ite_eq_left h]
      rfl
    · rw [ite_eq_right (fun h' => h (χ.eq_one_iff_conductor_eq_one.mpr h')), ite_eq_right h]
  rw [hsum, hmain] at H
  -- `S_χ` against the full sum
  have hfin : Summable (fun n : ℕ => if n ∈ P N then ψ n * cl n else 0) :=
    summable_of_ne_finset_zero (s := P N) (fun n hn => by rw [ite_eq_right hn])
  have hSP : SP N q β χ = ∑' n : ℕ, (if n ∈ P N then ψ n * cl n else 0) := by
    rw [tsum_eq_sum (s := P N) (fun n hn => by rw [ite_eq_right hn])]
    unfold SP
    refine sum_congr rfl fun p hp => ?_
    rw [ite_eq_left hp]
    have hcop := coprime_of_mem_P hN hq1 hq hp
    have hχψ : ψ p = χ p := by
      have := χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hcop)
      simpa using this
    rw [hχψ, w_eq_lam (mem_P.mp hp).2.1, hcl, mul_comm (p : ℝ) β]
  have hdiff : ‖SP N q β χ - ∑' n : ℕ, ψ n * cl n‖ ≤ Bsum N := by
    rw [hSP, ← hfin.tsum_sub hsumm]
    refine tsum_of_norm_bounded (hasSum_Bterm hN0) (fun n => ?_)
    by_cases hn : n ∈ P N
    · simp [hn]
    · rw [ite_eq_right hn, ite_eq_right hn, zero_sub, norm_neg]
      exact hcln n
  -- the error term of Helfgott's theorem
  have hsx := sqrt_x_ge hN
  have hsx0 : 0 < Real.sqrt (x N) := lt_of_lt_of_le (by norm_num) hsx
  have hq1' : (1 : ℝ) ≤ Real.sqrt (χ.conductor : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast Nat.pos_of_ne_zero hqs0
  have hA : 650400 / Real.sqrt (χ.conductor : ℝ) + 112 ≤ 650512 := by
    have := div_le_self (show (0 : ℝ) ≤ 650400 by norm_num) hq1'
    linarith
  have herr : x N * (5281 / 10 ^ 25 + (650400 / Real.sqrt (χ.conductor : ℝ) + 112) /
      Real.sqrt (x N)) ≤ x N * (5281 / 10 ^ 25) + 650512 * Real.sqrt (x N) := by
    have hdiv : x N / Real.sqrt (x N) = Real.sqrt (x N) := Real.div_sqrt
    calc x N * (5281 / 10 ^ 25 + (650400 / Real.sqrt (χ.conductor : ℝ) + 112) /
          Real.sqrt (x N))
        = x N * (5281 / 10 ^ 25) + (650400 / Real.sqrt (χ.conductor : ℝ) + 112) *
          (x N / Real.sqrt (x N)) := by ring
      _ = x N * (5281 / 10 ^ 25) + (650400 / Real.sqrt (χ.conductor : ℝ) + 112) *
          Real.sqrt (x N) := by rw [hdiv]
      _ ≤ x N * (5281 / 10 ^ 25) + 650512 * Real.sqrt (x N) := by gcongr
  calc ‖SP N q β χ - (if χ = 1 then S0 N β else 0)‖
      ≤ ‖SP N q β χ - ∑' n : ℕ, ψ n * cl n‖ +
        ‖(∑' n : ℕ, ψ n * cl n) - (if χ = 1 then S0 N β else 0)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ Bsum N + (x N * (5281 / 10 ^ 25) + 650512 * Real.sqrt (x N)) :=
        add_le_add hdiff (H.trans herr)
    _ = Bsum N + x N * (5281 / 10 ^ 25) + 650512 * Real.sqrt (x N) := by ring

/-- **Step 1.** `E(a) = φ⁻¹ ∑_χ χ(a) g(χ) ε_χ`. -/
theorem S_sub_eq {N : ℕ} (hN : 10 ^ 36 ≤ N) {q : ℕ} [NeZero q] (hq : q ≤ 300000) {a : ℕ}
    (ha : a ∈ Res q) (β : ℝ) :
    S N ((a : ℝ) / q + β) - muphi q * S0 N β =
      ((Nat.totient q : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        χ a * (gch q χ * (SP N q β χ - if χ = 1 then S0 N β else 0)) := by
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hS : S N ((a : ℝ) / q + β) = ((Nat.totient q : ℂ))⁻¹ *
      ∑ χ : DirichletCharacter ℂ q, χ a * (gch q χ * SP N q β χ) := by
    unfold S SP
    have hpt : ∀ p ∈ P N, (w N p : ℂ) * e (p * ((a : ℝ) / q + β)) =
        ((Nat.totient q : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ q,
          χ a * (gch q χ * (χ p * ((w N p : ℂ) * e (p * β)))) := by
      intro p hp
      rw [mul_add, e_add, e_eq_sum_char ha (coprime_of_mem_P hN hq1 hq hp)]
      simp only [mul_sum, sum_mul]
      refine sum_congr rfl fun χ _ => ?_
      ring
    rw [sum_congr rfl hpt, ← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun χ _ => ?_
    simp only [mul_sum]
  have hM : muphi q * S0 N β = ((Nat.totient q : ℂ))⁻¹ *
      ∑ χ : DirichletCharacter ℂ q, χ a * (gch q χ * (if χ = 1 then S0 N β else 0)) := by
    simp only [mul_ite, mul_zero]
    rw [sum_ite_eq' univ (1 : DirichletCharacter ℂ q), ite_eq_left (mem_univ _),
      MulChar.one_apply (isUnit_of_mem_Res ha), gch_one]
    unfold muphi
    ring
  rw [hS, hM, ← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun χ _ => ?_
  ring

/-- **Step 3, numerics.** `D ≤ εS x`. -/
theorem D_le {N : ℕ} (hN : 10 ^ 36 ≤ N) :
    Bsum N + x N * (5281 / 10 ^ 25) + 650512 * Real.sqrt (x N) ≤ εS * x N := by
  have hN0 : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hx := x_pos hN0
  have hB := Bsum_le hN
  have hsx := sqrt_x_ge hN
  have hsxx : Real.sqrt (x N) * Real.sqrt (x N) = x N := Real.mul_self_sqrt hx.le
  have h1 : 650512 * Real.sqrt (x N) ≤ 650512 * x N / (75 * 10 ^ 16) := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  unfold εS
  have : x N / 10 ^ 14 + x N * (5281 / 10 ^ 25) + 650512 * x N / (75 * 10 ^ 16) ≤
      1 / 10 ^ 12 * x N := by
    have : x N / 10 ^ 14 + x N * (5281 / 10 ^ 25) + 650512 * x N / (75 * 10 ^ 16) =
        (1 / 10 ^ 14 + 5281 / 10 ^ 25 + 650512 / (75 * 10 ^ 16)) * x N := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by norm_num) hx.le
  linarith

theorem S_approx (hMaj : HelfgottMajorArcsStatement) {N : ℕ} (hN : 10 ^ 36 ≤ N) {q : ℕ}
    (hq : q ∈ Qset) {β : ℝ} (hβ : |β| ≤ Lq N q) :
    ∑ a ∈ Res q, ‖S N ((a : ℝ) / q + β) - muphi q * S0 N β‖ ≤
        Nat.totient q * (εS * x N) ∧
      ∑ a ∈ Res q, ‖S N ((a : ℝ) / q + β) - muphi q * S0 N β‖ ^ 2 ≤
        2 * Nat.totient q * (εS * x N) ^ 2 := by
  obtain ⟨hq1, hq2⟩ := mem_Qset hq
  have : NeZero q := ⟨by omega⟩
  set D := Bsum N + x N * (5281 / 10 ^ 25) + 650512 * Real.sqrt (x N) with hDdef
  have hD : ∀ χ : DirichletCharacter ℂ q,
      ‖SP N q β χ - (if χ = 1 then S0 N β else 0)‖ ≤ D := norm_SP_sub_le hMaj hN hq2 hβ
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 1)
  have hDle : D ≤ εS * x N := D_le hN
  set φ := (Nat.totient q : ℝ) with hφdef
  have hφ : 0 < φ := by
    rw [hφdef]
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  set E : ℕ → ℝ := fun a => ‖S N ((a : ℝ) / q + β) - muphi q * S0 N β‖ with hE
  have hsq : ∑ a ∈ Res q, E a ^ 2 ≤ φ * D ^ 2 := by
    have hrw : ∀ a ∈ Res q, E a ^ 2 = φ⁻¹ ^ 2 * ‖∑ χ : DirichletCharacter ℂ q,
        χ a * (gch q χ * (SP N q β χ - if χ = 1 then S0 N β else 0))‖ ^ 2 := by
      intro a ha
      simp only [hE]
      rw [S_sub_eq hN hq2 ha β, norm_mul, mul_pow, norm_inv, Complex.norm_natCast]
    rw [sum_congr rfl hrw, ← mul_sum, sum_Res_norm_sq]
    have hg : ∑ χ : DirichletCharacter ℂ q,
        ‖gch q χ * (SP N q β χ - if χ = 1 then S0 N β else 0)‖ ^ 2 ≤ D ^ 2 * φ ^ 2 := by
      rw [← sum_norm_sq_gch, mul_sum]
      refine sum_le_sum fun χ _ => ?_
      rw [norm_mul, mul_pow, mul_comm]
      have h := pow_le_pow_left₀ (norm_nonneg _) (hD χ) 2
      exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
    calc φ⁻¹ ^ 2 * (φ * ∑ χ : DirichletCharacter ℂ q,
          ‖gch q χ * (SP N q β χ - if χ = 1 then S0 N β else 0)‖ ^ 2)
        ≤ φ⁻¹ ^ 2 * (φ * (D ^ 2 * φ ^ 2)) := by gcongr
      _ = φ * D ^ 2 := by field_simp
  have hE0 : ∀ a, 0 ≤ E a := fun a => norm_nonneg _
  have hl1 : ∑ a ∈ Res q, E a ≤ φ * D := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Res q) (f := E)
    rw [card_Res] at hcs
    have h2 : (∑ a ∈ Res q, E a) ^ 2 ≤ (φ * D) ^ 2 := by
      calc (∑ a ∈ Res q, E a) ^ 2 ≤ φ * ∑ a ∈ Res q, E a ^ 2 := hcs
        _ ≤ φ * (φ * D ^ 2) := by gcongr
        _ = (φ * D) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (sum_nonneg fun a _ => hE0 a) (by positivity)
      (by norm_num)).mp h2
  constructor
  · calc ∑ a ∈ Res q, E a ≤ φ * D := hl1
      _ ≤ φ * (εS * x N) := by gcongr
  · calc ∑ a ∈ Res q, E a ^ 2 ≤ φ * D ^ 2 := hsq
      _ ≤ φ * (εS * x N) ^ 2 := by gcongr
      _ ≤ 2 * φ * (εS * x N) ^ 2 := by
          have : 0 ≤ φ * (εS * x N) ^ 2 := by positivity
          linarith

end TwoPrimesSquare
