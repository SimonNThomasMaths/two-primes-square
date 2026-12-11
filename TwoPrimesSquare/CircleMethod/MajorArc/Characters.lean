module

public import TwoPrimesSquare.CircleMethod.MajorArc.Arcs
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Dirichlet characters modulo `q`: expansion of `e(an/q)`

For `a` and `n` prime to `q`,
`e(an/q) = φ(q)⁻¹ ∑_χ χ(a) χ(n) g(χ)` with `g(χ) = ∑_{v ∈ (ℤ/q)^×} χ̄(v) e(v/q)`.
No theory of Gauss sums is needed: we only use
* `g(1) = μ(q)` (Ramanujan's sum, by Möbius inversion),
* `∑_χ |g(χ)|² = φ(q)²` (orthogonality of characters),
* `∑_a |∑_χ χ(a) d_χ|² = φ(q) ∑_χ |d_χ|²` (orthogonality over residues).

Everything in this file is proved.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TwoPrimesSquare

open Finset ComplexConjugate

variable {q : ℕ}

/-- `g(χ) = ∑_{v ∈ (ℤ/q)^×} χ̄(v) e(v/q)`. -/
noncomputable def gch (q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ v ∈ Res q, conj (χ v) * e ((v : ℝ) / q)

theorem mem_Res {a : ℕ} : a ∈ Res q ↔ a < q ∧ a.Coprime q := by
  simp [Res]

theorem isUnit_of_mem_Res {a : ℕ} (ha : a ∈ Res q) : IsUnit (a : ZMod q) :=
  (ZMod.isUnit_iff_coprime a q).mpr (mem_Res.mp ha).2

theorem natCast_inj_of_mem_Res {v w : ℕ} (hv : v ∈ Res q) (hw : w ∈ Res q) :
    (v : ZMod q) = (w : ZMod q) ↔ v = w := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (mem_Res.mp hv).1,
    Nat.mod_eq_of_lt (mem_Res.mp hw).1]

/-- A sum over `range q` is a sum over `ZMod q`. -/
theorem sum_range_eq_sum_zmod [NeZero q] (F : ZMod q → ℂ) :
    ∑ a ∈ range q, F a = ∑ b : ZMod q, F b := by
  refine Finset.sum_nbij' (fun a => (a : ZMod q)) (fun b => b.val) ?_ ?_ ?_ ?_ ?_
  · intro a _; exact mem_univ _
  · intro b _; exact mem_range.mpr (ZMod.val_lt b)
  · intro a ha; exact ZMod.val_cast_of_lt (mem_range.mp ha)
  · intro b _; exact ZMod.natCast_zmod_val b
  · intro a _; rfl

/-- A sum over the reduced residues of a function vanishing off the units. -/
theorem sum_Res_eq [NeZero q] (F : ZMod q → ℂ) (hF : ∀ b, ¬ IsUnit b → F b = 0) :
    ∑ a ∈ Res q, F a = ∑ b : ZMod q, F b := by
  rw [Res, sum_filter, ← sum_range_eq_sum_zmod]
  refine sum_congr rfl fun a _ => ?_
  split_ifs with h
  · rfl
  · exact (hF _ (by rwa [ZMod.isUnit_iff_coprime])).symm

/-- `χ̄(u) = χ(u⁻¹)` on units. -/
theorem conj_apply_of_isUnit (χ : DirichletCharacter ℂ q) {u : ZMod q} (hu : IsUnit u) :
    conj (χ u) = χ u⁻¹ := by
  have h1 : χ u⁻¹ * χ u = 1 := by
    rw [← map_mul, ZMod.inv_mul_of_unit u hu, map_one]
  have hn : ‖χ u‖ = 1 := by
    have := χ.unit_norm_eq_one hu.unit
    rwa [IsUnit.unit_spec] at this
  have h2 : conj (χ u) * χ u = 1 := by
    rw [Complex.conj_mul', hn]
    simp
  have hne : χ u ≠ 0 := by
    intro h
    rw [h, mul_zero] at h1
    exact zero_ne_one h1
  exact mul_right_cancel₀ hne (h2.trans h1.symm)

/-- Orthogonality over characters. -/
theorem sum_conj_mul_eq [NeZero q] {v : ZMod q} (hv : IsUnit v) (b : ZMod q) :
    ∑ χ : DirichletCharacter ℂ q, conj (χ v) * χ b =
      if v = b then (Nat.totient q : ℂ) else 0 := by
  simp_rw [conj_apply_of_isUnit _ hv]
  exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ hv b

open scoped Classical in
/-- Orthogonality over residues. -/
theorem sum_Res_mul_conj [NeZero q] (χ ψ : DirichletCharacter ℂ q) :
    ∑ a ∈ Res q, χ a * conj (ψ a) = if χ = ψ then (Nat.totient q : ℂ) else 0 := by
  have hpt : ∀ b : ZMod q, χ b * conj (ψ b) = (χ * ψ⁻¹) b := by
    intro b
    rw [MulChar.mul_apply, ← MulChar.star_apply' ψ b]
    rfl
  rw [sum_Res_eq (fun b => χ b * conj (ψ b)) ?_]
  · simp_rw [hpt]
    split_ifs with h
    · subst h
      rw [mul_inv_cancel, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
    · exact MulChar.sum_eq_zero_of_ne_one (fun h' => h (mul_inv_eq_one.mp h'))
  · intro b hb
    simp [MulChar.map_nonunit χ hb]

/-- **Expansion of `e(an/q)` in characters.** -/
theorem e_eq_sum_char [NeZero q] {a n : ℕ} (ha : a ∈ Res q) (hn : n.Coprime q) :
    e ((n : ℝ) * ((a : ℝ) / q)) =
      ((Nat.totient q : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ a * χ n * gch q χ := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hφ : (Nat.totient q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  obtain ⟨r, hr⟩ : ∃ r, r = (a * n) % q := ⟨_, rfl⟩
  have hrq : r < q := hr ▸ Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne q))
  have hrcast : ((a * n : ℕ) : ZMod q) = (r : ZMod q) := by rw [hr, ZMod.natCast_mod]
  have hrR : r ∈ Res q := by
    rw [mem_Res]
    refine ⟨hrq, ?_⟩
    rw [← ZMod.isUnit_iff_coprime, ← hrcast, ZMod.isUnit_iff_coprime]
    exact Nat.coprime_mul_iff_left.mpr ⟨(mem_Res.mp ha).2, hn⟩
  have key : ∑ χ : DirichletCharacter ℂ q, χ a * χ n * gch q χ =
      (Nat.totient q : ℂ) * e ((r : ℝ) / q) := by
    simp only [gch, mul_sum]
    rw [sum_comm]
    have hv : ∀ v ∈ Res q, ∑ χ : DirichletCharacter ℂ q,
        χ a * χ n * (conj (χ v) * e ((v : ℝ) / q)) =
        (if v = r then (Nat.totient q : ℂ) * e ((r : ℝ) / q) else 0) := by
      intro v hv
      have h1 : ∀ χ : DirichletCharacter ℂ q, χ a * χ n * (conj (χ v) * e ((v : ℝ) / q)) =
          conj (χ v) * χ ((a * n : ℕ) : ZMod q) * e ((v : ℝ) / q) := by
        intro χ
        push_cast
        rw [map_mul]
        ring
      simp_rw [h1, ← sum_mul, sum_conj_mul_eq (isUnit_of_mem_Res hv), hrcast,
        natCast_inj_of_mem_Res hv hrR]
      by_cases hvr : v = r
      · rw [ite_eq_left hvr, ite_eq_left hvr, hvr]
      · rw [ite_eq_right hvr, ite_eq_right hvr, zero_mul]
    rw [sum_congr rfl hv, sum_ite_eq' (Res q) r, ite_eq_left hrR]
  rw [key, ← mul_assoc, inv_mul_cancel₀ hφ, one_mul]
  have hdiv : (n : ℝ) * ((a : ℝ) / q) = (((a * n) / q : ℕ) : ℝ) + (r : ℝ) / q := by
    have h := Nat.div_add_mod (a * n) q
    have h' : ((q * ((a * n) / q) + r : ℕ) : ℝ) = ((a * n : ℕ) : ℝ) := by rw [hr, h]
    push_cast at h'
    field_simp
    linarith [h']
  rw [hdiv, e_add, e_natCast, one_mul]

/-- **Ramanujan's sum** `c_q(1) = μ(q)`: `g(1) = μ(q)`. -/
theorem gch_one [NeZero q] : gch q 1 = ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have h1 : gch q 1 = ∑ v ∈ (range q).filter (fun a => a.Coprime q), e ((v : ℝ) / q) := by
    unfold gch Res
    refine sum_congr rfl fun v hv => ?_
    rw [MulChar.one_apply (isUnit_of_mem_Res hv), map_one, one_mul]
  rw [h1, sum_coprime_eq q hq]
  have h2 : ∀ d ∈ q.divisors, ∑ a ∈ (range q).filter (fun a => d ∣ a), e ((a : ℝ) / q) =
      if d = q then 1 else 0 := by
    intro d hd
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    rw [sum_filter_dvd q d hd0 hdq]
    obtain ⟨m, hm⟩ : ∃ m, m = q / d := ⟨_, rfl⟩
    rw [← hm]
    have hqdm : q = d * m := by rw [hm]; exact (Nat.mul_div_cancel' hdq).symm
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, mul_zero] at hqdm; omega
      · exact h
    have hpt : ∀ b ∈ range m, e (((d * b : ℕ) : ℝ) / q) = e ((((b : ℤ) * 1 : ℤ) : ℝ) / m) := by
      intro b _
      congr 1
      rw [hqdm]
      push_cast
      have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      have : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
      field_simp
    rw [sum_congr rfl hpt, sum_e_range m hm0 1]
    have hiff : ((m : ℤ) ∣ 1) ↔ d = q := by
      rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, Int.natCast_dvd_natCast, Nat.dvd_one]
      constructor
      · intro h
        rw [hqdm, h, mul_one]
      · intro h
        rw [hm, h, Nat.div_self hq]
    by_cases h : d = q
    · have hm1 : m = 1 := by rw [hm, h, Nat.div_self hq]
      rw [ite_eq_left (hiff.mpr h), ite_eq_left h, hm1]
      simp
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
  rw [sum_congr rfl (fun d hd => by rw [h2 d hd])]
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq' q.divisors q, ite_eq_left (Nat.mem_divisors_self q hq.ne')]

/-- `((‖z‖² : ℝ) : ℂ) = z z̄`. -/
theorem ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.mul_conj']
  push_cast
  rfl

open scoped Classical in
/-- **Parseval over residues**: `∑_a |∑_χ χ(a) d_χ|² = φ(q) ∑_χ |d_χ|²`. -/
theorem sum_Res_norm_sq [NeZero q] (d : DirichletCharacter ℂ q → ℂ) :
    ∑ a ∈ Res q, ‖∑ χ : DirichletCharacter ℂ q, χ a * d χ‖ ^ 2 =
      Nat.totient q * ∑ χ : DirichletCharacter ℂ q, ‖d χ‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.ofReal_pow, ofReal_norm_sq]
  have hexp : ∀ a : ℕ, (∑ χ : DirichletCharacter ℂ q, χ a * d χ) *
      conj (∑ ψ : DirichletCharacter ℂ q, ψ a * d ψ) =
      ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ q,
        d χ * conj (d ψ) * (χ a * conj (ψ a)) := by
    intro a
    rw [map_sum, sum_mul_sum]
    refine sum_congr rfl fun χ _ => sum_congr rfl fun ψ _ => ?_
    rw [map_mul]
    ring
  simp_rw [hexp]
  rw [sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun χ _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum, sum_Res_mul_conj, mul_ite, mul_zero]
  rw [sum_ite_eq univ χ, ite_eq_left (mem_univ _)]
  ring

/-- **Parseval over characters**: `∑_χ |g(χ)|² = φ(q)²`. -/
theorem sum_norm_sq_gch [NeZero q] :
    ∑ χ : DirichletCharacter ℂ q, ‖gch q χ‖ ^ 2 = (Nat.totient q : ℝ) ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.ofReal_pow, ofReal_norm_sq]
  have hexp : ∀ χ : DirichletCharacter ℂ q, gch q χ * conj (gch q χ) =
      ∑ v ∈ Res q, ∑ w ∈ Res q, e ((v : ℝ) / q) * conj (e ((w : ℝ) / q)) *
        (conj (χ v) * χ w) := by
    intro χ
    unfold gch
    rw [map_sum, sum_mul_sum]
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    rw [map_mul, Complex.conj_conj]
    ring
  simp_rw [hexp]
  rw [sum_comm]
  have hv : ∀ v ∈ Res q, ∑ χ : DirichletCharacter ℂ q, ∑ w ∈ Res q,
      e ((v : ℝ) / q) * conj (e ((w : ℝ) / q)) * (conj (χ v) * χ w) =
      (Nat.totient q : ℂ) := by
    intro v hv
    rw [sum_comm]
    simp_rw [← mul_sum, sum_conj_mul_eq (isUnit_of_mem_Res hv)]
    have hw : ∀ w ∈ Res q, e ((v : ℝ) / q) * conj (e ((w : ℝ) / q)) *
        (if (v : ZMod q) = (w : ZMod q) then (Nat.totient q : ℂ) else 0) =
        if v = w then (Nat.totient q : ℂ) else 0 := by
      intro w hw
      by_cases h : v = w
      · subst h
        rw [ite_eq_left rfl, ite_eq_left rfl, ← ofReal_norm_sq, norm_e]
        simp
      · have h' : ¬ ((v : ZMod q) = (w : ZMod q)) := by rwa [natCast_inj_of_mem_Res hv hw]
        rw [ite_eq_right h', ite_eq_right h, mul_zero]
    rw [sum_congr rfl hw, sum_ite_eq (Res q) v, ite_eq_left hv]
  rw [sum_congr rfl hv, sum_const, card_Res]
  simp [sq]

end TwoPrimesSquare
