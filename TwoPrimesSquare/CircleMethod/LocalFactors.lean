module

public import TwoPrimesSquare.CircleMethod.SingularSeries
public import TwoPrimesSquare.CircleMethod.Orthogonality
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# The local factors of the singular series (major-arc step 3)

The circle method produces, from the arcs around `a/q`, the local factor
`A_N(q) = (μ(q)²/φ(q)²) ∑_{a < q, gcd(a,q)=1} (G(a,q)/q) e(-aN/q)`, where
`G(a,q) = ∑_{y < q} e(ay²/q)` is the quadratic Gauss sum. We prove:

* `A_eq_prod_localFactor`: for odd squarefree `q`, `A_N(q) = ∏_{p | q} (N/p)/(p - 1)²`;
* `A_eq_zero_of_even`: `A_N(q) = 0` for even `q`;
* `sum_A_eq_SS`: summed over the moduli of the major arcs (odd `q ≤ r₀`, even `q ≤ 2r₀`),
  `∑ A_N(q) = 𝔖_{r₀}(N)`.

**Method.** Write `B_N(q) = ∑_{(a,q)=1} ∑_{y < q} e(a(y² - N)/q)`, so that
`A_N(q) = μ(q)² B_N(q)/(q φ(q)²)`. Removing the condition `(a,q) = 1` by Möbius inversion
and summing the geometric series over `a` gives `B_N(q) = q ∑_{d | q} μ(d) ρ_N(q/d)`, where
`ρ_N(m) = #{y mod m : y² ≡ N (mod m)}`. The function `ρ_N` is multiplicative by the Chinese
remainder theorem, so `μ * ρ_N` is multiplicative, with value `ρ_N(p) - 1` at a prime `p`.
Finally `ρ_N(p) - 1 = (N/p)` for odd `p` (Mathlib: `quadraticChar_card_sqrts`) and
`ρ_N(2) = 1`.

Everything in this file is proved.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TwoPrimesSquare

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-! ### Definitions -/

/-- The quadratic Gauss sum `G(a, q) = ∑_{y < q} e(ay²/q)`. -/
noncomputable def G (a q : ℕ) : ℂ := ∑ y ∈ range q, e (((a * y ^ 2 : ℕ) : ℝ) / q)

/-- The local factor `A_N(q) = (μ(q)²/φ(q)²) ∑_{a < q, (a,q)=1} (G(a,q)/q) e(-aN/q)`. -/
noncomputable def A (N q : ℕ) : ℂ :=
  (((μ q : ℤ) : ℂ) ^ 2 / ((Nat.totient q : ℕ) : ℂ) ^ 2) *
    ∑ a ∈ (range q).filter (fun a => a.Coprime q),
      G a q / q * e (-(((a * N : ℕ) : ℝ) / q))

/-- `B_N(q) = ∑_{a < q, (a,q)=1} ∑_{y < q} e(a(y² - N)/q)`. -/
noncomputable def B (N q : ℕ) : ℂ :=
  ∑ a ∈ (range q).filter (fun a => a.Coprime q),
    ∑ y ∈ range q, e ((((a : ℤ) * ((y : ℤ) ^ 2 - N) : ℤ) : ℝ) / q)

/-- `ρ_N(m) = #{y < m : y² ≡ N (mod m)}`. -/
def rhoCount (N m : ℕ) : ℕ :=
  ((range m).filter (fun y : ℕ => ((y : ZMod m)) ^ 2 = (N : ZMod m))).card

/-- `ρ_N` as an arithmetic function. -/
def rhoA (N : ℕ) : ArithmeticFunction ℤ := ⟨fun m => (rhoCount N m : ℤ), by simp [rhoCount]⟩

theorem rhoA_apply (N m : ℕ) : rhoA N m = (rhoCount N m : ℤ) := rfl

/-! ### The geometric sum -/

/-- `∑_{b < m} e(bk/m) = m [m | k]`. -/
theorem sum_e_range (m : ℕ) (hm : 0 < m) (k : ℤ) :
    ∑ b ∈ range m, e ((((b : ℤ) * k : ℤ) : ℝ) / m) = if (m : ℤ) ∣ k then (m : ℂ) else 0 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hpow : ∀ b : ℕ, e ((((b : ℤ) * k : ℤ) : ℝ) / m) = e ((k : ℝ) / m) ^ b := by
    intro b
    unfold e
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  simp_rw [hpow]
  have hint : ∀ j : ℤ, e (j : ℝ) = 1 := by
    intro j
    unfold e
    rw [show (2 * Real.pi * Complex.I * ((j : ℝ) : ℂ)) = (j : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I j
  split_ifs with h
  · have h1 : e ((k : ℝ) / m) = 1 := by
      obtain ⟨j, hj⟩ := h
      rw [show ((k : ℝ) / m) = (j : ℝ) by rw [hj]; push_cast; field_simp]
      exact hint j
    simp [h1]
  · have hz1 : e ((k : ℝ) / m) ≠ 1 := by
      intro h1
      unfold e at h1
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hkm : ((((k : ℝ) / m : ℝ)) : ℂ) = (n : ℂ) := by
        apply mul_right_cancel₀ hpi
        rw [← hn]
        ring
      have hkm' : (k : ℝ) / m = n := by exact_mod_cast hkm
      apply h
      refine ⟨n, ?_⟩
      have : (k : ℝ) = n * m := by field_simp at hkm'; linarith
      exact_mod_cast (by linarith : (k : ℝ) = (m : ℝ) * n)
    have hzm : e ((k : ℝ) / m) ^ m = 1 := by
      rw [← hpow m]
      rw [show ((((m : ℤ) * k : ℤ) : ℝ) / m) = (k : ℝ) by push_cast; field_simp]
      exact hint k
    rw [geom_sum_eq hz1, hzm, sub_self, zero_div]

/-! ### Möbius inversion of the coprimality condition -/

theorem sum_divisors_moebius_complex (n : ℕ) :
    ∑ d ∈ n.divisors, ((μ d : ℤ) : ℂ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← Int.cast_sum, h]
  split_ifs <;> simp

theorem sum_coprime_eq (q : ℕ) (hq : 0 < q) (F : ℕ → ℂ) :
    ∑ a ∈ (range q).filter (fun a => a.Coprime q), F a =
      ∑ d ∈ q.divisors, ((μ d : ℤ) : ℂ) * ∑ a ∈ (range q).filter (fun a => d ∣ a), F a := by
  rw [sum_filter]
  have hterm : ∀ a ∈ range q, (if a.Coprime q then F a else 0) =
      ∑ d ∈ (a.gcd q).divisors, ((μ d : ℤ) : ℂ) * F a := by
    intro a _
    rw [← sum_mul, sum_divisors_moebius_complex]
    simp [Nat.Coprime]
  rw [sum_congr rfl hterm]
  simp_rw [mul_sum]
  refine sum_comm' fun a d => ?_
  simp only [mem_range, Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨ha, ⟨hda, hdq⟩, _⟩
    exact ⟨⟨ha, hda⟩, hdq, hq.ne'⟩
  · rintro ⟨⟨ha, hda⟩, hdq, _⟩
    exact ⟨ha, ⟨hda, hdq⟩, (Nat.gcd_pos_of_pos_right _ hq).ne'⟩

/-- Reindexing the multiples of `d` below `q = dm` by `b < m`. -/
theorem sum_filter_dvd (q d : ℕ) (hd : 0 < d) (hdq : d ∣ q) (F : ℕ → ℂ) :
    ∑ a ∈ (range q).filter (fun a => d ∣ a), F a = ∑ b ∈ range (q / d), F (d * b) := by
  obtain ⟨m, rfl⟩ := hdq
  rw [Nat.mul_div_cancel_left m hd]
  rw [← sum_image (s := range m) (g := fun b => d * b)
    (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hd h)]
  congr 1
  ext a
  simp only [mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨ha, b, rfl⟩
    exact ⟨b, (Nat.mul_lt_mul_left hd).mp ha, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨(Nat.mul_lt_mul_left hd).mpr hb, dvd_mul_right d b⟩

/-! ### Counting square roots -/

/-- The count is periodic: `#{y < mk : y² ≡ N (mod m)} = k ρ_N(m)`. -/
theorem card_filter_range_mul (N m k : ℕ) :
    ((range (m * k)).filter (fun y : ℕ => ((y : ZMod m)) ^ 2 = (N : ZMod m))).card =
      k * rhoCount N m := by
  unfold rhoCount
  induction k with
  | zero => simp
  | succ k ih =>
    rw [card_filter] at ih ⊢
    rw [card_filter, Nat.mul_succ, sum_range_add, ih]
    have hshift : ∀ x : ℕ, ((m * k + x : ℕ) : ZMod m) = (x : ZMod m) := by
      intro x
      push_cast
      simp
    simp only [hshift]
    rw [card_filter]
    ring

/-- `ρ_N(m)` counted in `ZMod m`. -/
theorem rhoCount_eq_card_zmod (N m : ℕ) [NeZero m] :
    rhoCount N m = (univ.filter (fun z : ZMod m => z ^ 2 = (N : ZMod m))).card := by
  unfold rhoCount
  refine card_bij' (fun y _ => (y : ZMod m)) (fun z _ => z.val) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [mem_filter, mem_range] at hy
    simp [hy.2]
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    simp only [mem_filter, mem_range, ZMod.natCast_zmod_val]
    exact ⟨ZMod.val_lt z, hz⟩
  · intro y hy
    simp only [mem_filter, mem_range] at hy
    exact ZMod.val_cast_of_lt hy.1
  · intro z _
    exact ZMod.natCast_zmod_val z

/-- The Chinese remainder theorem for square roots. -/
theorem card_sq_eq_mul (N m n : ℕ) [NeZero m] [NeZero n] [NeZero (m * n)] (h : m.Coprime n) :
    (univ.filter (fun z : ZMod (m * n) => z ^ 2 = (N : ZMod (m * n)))).card =
      (univ.filter (fun z : ZMod m => z ^ 2 = (N : ZMod m))).card *
        (univ.filter (fun z : ZMod n => z ^ 2 = (N : ZMod n))).card := by
  rw [← card_product]
  set E := ZMod.chineseRemainder h
  refine card_bij' (fun z _ => E z) (fun w _ => E.symm w) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    have h2 := congrArg E hz
    rw [map_pow, map_natCast] at h2
    simp only [mem_product, mem_filter, mem_univ, true_and]
    exact ⟨by simpa using congrArg Prod.fst h2, by simpa using congrArg Prod.snd h2⟩
  · intro w hw
    simp only [mem_product, mem_filter, mem_univ, true_and] at hw
    simp only [mem_filter, mem_univ, true_and]
    apply E.injective
    rw [map_pow, map_natCast, RingEquiv.apply_symm_apply]
    ext
    · simpa using hw.1
    · simpa using hw.2
  · intro z _
    simp
  · intro w _
    simp

theorem rhoCount_one (N : ℕ) : rhoCount N 1 = 1 := by
  unfold rhoCount
  rw [range_one, filter_singleton, ite_eq_left (Subsingleton.elim _ _)]
  rfl

theorem rhoCount_zero (N : ℕ) : rhoCount N 0 = 0 := by simp [rhoCount]

theorem rhoCount_mul (N m n : ℕ) (h : m.Coprime n) :
    rhoCount N (m * n) = rhoCount N m * rhoCount N n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [rhoCount_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [rhoCount_zero]
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (m * n) := ⟨(Nat.mul_pos hm hn).ne'⟩
  rw [rhoCount_eq_card_zmod, rhoCount_eq_card_zmod, rhoCount_eq_card_zmod]
  exact card_sq_eq_mul N m n h

theorem isMultiplicative_rhoA (N : ℕ) : (rhoA N).IsMultiplicative := by
  refine ⟨by simp [rhoA_apply, rhoCount_one], fun {m n} h => ?_⟩
  simp only [rhoA_apply, rhoCount_mul N m n h]
  push_cast
  ring

/-- `ρ_N(p) = (N/p) + 1` for an odd prime `p`. -/
theorem rhoCount_prime (N p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (rhoCount N p : ℝ) = legendre N p + 1 := by
  have := Fact.mk hp
  rw [rhoCount_eq_card_zmod]
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hc := quadraticChar_card_sqrts hchar (N : ZMod p)
  rw [Set.toFinset_ofPred] at hc
  have hleg : legendre N p = (quadraticChar (ZMod p) (N : ZMod p) : ℝ) := by
    unfold legendre
    split_ifs with h0 hsq
    · simp [h0]
    · rw [(quadraticChar_one_iff_isSquare h0).mpr hsq]
      simp
    · rw [quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
      simp
  rw [hleg]
  have hc' : ((univ.filter (fun z : ZMod p => z ^ 2 = (N : ZMod p))).card : ℤ) =
      quadraticChar (ZMod p) (N : ZMod p) + 1 := by
    convert hc using 3
  exact_mod_cast hc'

/-- `ρ_N(2) = 1`. -/
theorem rhoCount_two (N : ℕ) : rhoCount N 2 = 1 := by
  unfold rhoCount
  generalize (N : ZMod 2) = c
  fin_cases c <;> decide

/-! ### Evaluation of `B_N(q)` -/

theorem B_eq (N q : ℕ) (hq : 0 < q) :
    B N q = q * ∑ d ∈ q.divisors, ((μ d : ℤ) : ℂ) * (rhoCount N (q / d) : ℂ) := by
  unfold B
  rw [sum_coprime_eq q hq, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  obtain ⟨m, hm⟩ := Nat.dvd_of_mem_divisors hd
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, mul_zero] at hm; omega
    · exact h0
  rw [sum_filter_dvd q d hd0 ⟨m, hm⟩]
  have hqd : q / d = m := by rw [hm, Nat.mul_div_cancel_left _ hd0]
  rw [hqd]
  have hterm : ∀ b y : ℕ, e ((((((d * b : ℕ) : ℤ)) * ((y : ℤ) ^ 2 - N) : ℤ) : ℝ) / q) =
      e ((((b : ℤ) * ((y : ℤ) ^ 2 - N) : ℤ) : ℝ) / m) := by
    intro b y
    congr 1
    have hd' : (d : ℝ) ≠ 0 := by positivity
    have hm' : (m : ℝ) ≠ 0 := by positivity
    rw [hm]
    push_cast
    field_simp
  simp_rw [hterm]
  rw [sum_comm]
  simp_rw [sum_e_range m hm0]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  have hcount : ((range q).filter (fun y : ℕ => (m : ℤ) ∣ ((y : ℤ) ^ 2 - N))).card =
      d * rhoCount N m := by
    rw [hm, mul_comm d m, ← card_filter_range_mul]
    congr 1
    ext y
    simp only [mem_filter, mem_range, and_congr_right_iff]
    intro _
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero
  rw [hcount, mul_comm (μ d : ℂ)]
  rw [hm]
  push_cast
  ring

theorem sum_G_eq_B (N q : ℕ) :
    ∑ a ∈ (range q).filter (fun a => a.Coprime q), G a q * e (-(((a * N : ℕ) : ℝ) / q)) =
      B N q := by
  unfold G B
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [← e_add]
  congr 1
  push_cast
  ring

/-- `A_N(q) = (μ(q)²/φ(q)²) ∑_{d | q} μ(d) ρ_N(q/d)`. -/
theorem A_eq_conv (N q : ℕ) (hq : 0 < q) :
    A N q = (((μ q : ℤ) : ℂ) ^ 2 / ((Nat.totient q : ℕ) : ℂ) ^ 2) *
      ∑ d ∈ q.divisors, ((μ d : ℤ) : ℂ) * (rhoCount N (q / d) : ℂ) := by
  unfold A
  congr 1
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h1 : ∑ a ∈ (range q).filter (fun a => a.Coprime q),
      G a q / q * e (-(((a * N : ℕ) : ℝ) / q)) =
      (∑ a ∈ (range q).filter (fun a => a.Coprime q), G a q * e (-(((a * N : ℕ) : ℝ) / q))) /
        q := by
    rw [sum_div]
    refine sum_congr rfl fun a _ => ?_
    ring
  rw [h1, sum_G_eq_B, B_eq N q hq]
  field_simp

/-! ### Multiplicativity and the value on squarefree `q` -/

theorem conv_eq (N q : ℕ) :
    ∑ d ∈ q.divisors, ((μ d : ℤ) : ℂ) * (rhoCount N (q / d) : ℂ) =
      (((μ : ArithmeticFunction ℤ) * rhoA N) q : ℂ) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => μ a * rhoA N b)]
  push_cast
  rfl

theorem conv_prime (N p : ℕ) (hp : p.Prime) :
    ((μ : ArithmeticFunction ℤ) * rhoA N) p = (rhoCount N p : ℤ) - 1 := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => μ a * rhoA N b),
    hp.divisors, sum_pair (Ne.symm hp.one_lt.ne'), moebius_apply_one,
    moebius_apply_prime hp, Nat.div_one, Nat.div_self hp.pos]
  simp [rhoA_apply, rhoCount_one]
  ring

theorem totient_prod_primes (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    ((Nat.totient (∏ p ∈ t, p) : ℕ) : ℂ) = ∏ p ∈ t, ((p : ℂ) - 1) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha := ht a (mem_insert_self a t)
    have ht' : ∀ p ∈ t, p.Prime := fun p hp => ht p (mem_insert_of_mem hp)
    rw [prod_insert hat, prod_insert hat]
    have hcop : a.Coprime (∏ p ∈ t, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact (Nat.coprime_primes ha (ht' p hp)).mpr fun h => hat (h ▸ hp)
    rw [Nat.totient_mul hcop, Nat.totient_prime ha]
    push_cast [Nat.cast_sub ha.one_lt.le]
    rw [ih ht']

/-- For squarefree `q ≥ 1`, `A_N(q) = ∏_{p | q} (ρ_N(p) - 1)/(p - 1)²`. -/
theorem A_eq_prod (N q : ℕ) (hq : Squarefree q) :
    A N q = ∏ p ∈ q.primeFactors, (((rhoCount N p : ℂ) - 1) / ((p : ℂ) - 1) ^ 2) := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero hq.ne_zero
  rw [A_eq_conv N q hq0, conv_eq]
  have hmu : ((μ q : ℤ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast moebius_sq_eq_one_of_squarefree hq
  have hprod : (((μ : ArithmeticFunction ℤ) * rhoA N) q : ℂ) =
      ∏ p ∈ q.primeFactors, ((rhoCount N p : ℂ) - 1) := by
    rw [← (isMultiplicative_moebius.mul (isMultiplicative_rhoA N)).prod_primeFactors hq]
    push_cast
    refine prod_congr rfl fun p hp => ?_
    rw [conv_prime N p (Nat.prime_of_mem_primeFactors hp)]
    push_cast
    ring
  have htot : ((Nat.totient q : ℕ) : ℂ) = ∏ p ∈ q.primeFactors, ((p : ℂ) - 1) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hq]
    exact totient_prod_primes _ fun p hp => Nat.prime_of_mem_primeFactors hp
  rw [hmu, hprod, htot, ← prod_pow, prod_div_distrib]
  ring

/-- **The local factor for odd squarefree `q`**: `A_N(q) = ∏_{p | q} (N/p)/(p - 1)²`. -/
theorem A_eq_prod_localFactor (N q : ℕ) (hq : Squarefree q) (hodd : Odd q) :
    A N q = ((∏ p ∈ q.primeFactors, localFactor N p : ℝ) : ℂ) := by
  rw [A_eq_prod N q hq]
  push_cast
  refine prod_congr rfl fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
  have hr := rhoCount_prime N p hpp hp2
  unfold localFactor
  have : ((rhoCount N p : ℂ) - 1) = ((legendre N p : ℝ) : ℂ) := by
    have h' : ((rhoCount N p : ℝ) : ℂ) = ((legendre N p + 1 : ℝ) : ℂ) := by rw [hr]
    push_cast at h'
    rw [h']
    ring
  rw [this]
  push_cast
  rfl

/-- `A_N(q) = 0` for even `q`. -/
theorem A_eq_zero_of_even (N q : ℕ) (hq : 0 < q) (heven : Even q) : A N q = 0 := by
  by_cases hsq : Squarefree q
  · rw [A_eq_prod N q hsq]
    refine prod_eq_zero (i := 2) ?_ ?_
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp heven, hq.ne'⟩
    · simp [rhoCount_two]
  · unfold A
    simp [moebius_eq_zero_of_not_squarefree hsq]

/-- `A_N(q) = 0` for `q` not squarefree. -/
theorem A_eq_zero_of_not_squarefree (N q : ℕ) (hsq : ¬ Squarefree q) : A N q = 0 := by
  unfold A
  simp [moebius_eq_zero_of_not_squarefree hsq]

/-- **The singular series from the circle method.** Summed over the moduli of the major arcs
`𝔐_{δ₀,r₀}` (odd `q ≤ r₀`, even `q ≤ 2r₀`), the local factors give `𝔖_{r₀}(N)`. -/
theorem sum_A_eq_SS (N : ℕ) :
    ∑ q ∈ (Icc 1 r₀).filter Odd, A N q + ∑ q ∈ (Icc 1 (2 * r₀)).filter Even, A N q =
      (SS N : ℂ) := by
  have heven : ∑ q ∈ (Icc 1 (2 * r₀)).filter Even, A N q = 0 := by
    refine sum_eq_zero fun q hq => ?_
    simp only [mem_filter, mem_Icc] at hq
    exact A_eq_zero_of_even N q (by omega) hq.2
  rw [heven, add_zero]
  rw [← sum_filter_add_sum_filter_not ((Icc 1 r₀).filter Odd) Squarefree]
  have hnot : ∑ q ∈ ((Icc 1 r₀).filter Odd).filter (fun q => ¬ Squarefree q), A N q = 0 :=
    sum_eq_zero fun q hq => A_eq_zero_of_not_squarefree N q (mem_filter.mp hq).2
  rw [hnot, add_zero, filter_filter]
  unfold SS oddSqfree
  push_cast
  refine sum_congr rfl fun q hq => ?_
  simp only [mem_filter] at hq
  rw [A_eq_prod_localFactor N q hq.2.2 hq.2.1]
  push_cast
  rfl

end TwoPrimesSquare
