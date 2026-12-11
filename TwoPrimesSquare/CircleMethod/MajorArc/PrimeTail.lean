module

public import TwoPrimesSquare.CircleMethod.MajorArc.Defs
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The von Mangoldt mass outside `P(N)`

`λ(n) = Λ(n) η(n/x)`. The sum `S(α)` runs over the primes of `P(N)` (those with
`√x < p ≤ 8N`); Helfgott's sums run over all `n ≥ 1` with weight `Λ(n)`. The difference is
bounded by
`B(N) = ∑_{n ∉ P(N)} λ(n) ≤ ψ(√x) + (ψ(8N) − θ(8N)) + ∑_{n > 8N} λ(n) ≤ x/10^14`
for `N ≥ 10^36`.

* `ψ(y) ≤ (log 4 + 4) y` and `ψ(y) − θ(y) ≤ 2√y log y` are Mathlib's
  (`Chebyshev.sum_range_vonMangoldt_le`, `Chebyshev.psi_sub_theta_le`).
* The tail uses summation by parts against the antitone weight `e^{-7 max(n, 8N+1)/x}`
  (`η(t) ≤ e^{-7t}` for `t ≥ 14`) and a geometric sum.

Everything in this file is proved.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TwoPrimesSquare

open Finset ArithmeticFunction

/-- `λ(n) = Λ(n) η(n/x)`. -/
noncomputable def lam (N n : ℕ) : ℝ := vonMangoldt n * η (n / x N)

theorem η_nonneg (t : ℝ) : 0 ≤ η t := (Real.exp_pos _).le

theorem η_le_one (t : ℝ) : η t ≤ 1 := by
  unfold η
  rw [Real.exp_le_one_iff]
  nlinarith [sq_nonneg t]

theorem lam_nonneg (N n : ℕ) : 0 ≤ lam N n := mul_nonneg vonMangoldt_nonneg (η_nonneg _)

theorem lam_le (N n : ℕ) : lam N n ≤ vonMangoldt n :=
  mul_le_of_le_one_right vonMangoldt_nonneg (η_le_one _)

/-- **Summation by parts** with Chebyshev's bound `∑_{n < M} Λ(n) ≤ (log 4 + 4) M`. -/
theorem sum_vonMangoldt_mul_le (f : ℕ → ℝ) (hf : Antitone f) (hf0 : ∀ n, 0 ≤ f n) (M : ℕ) :
    ∑ n ∈ range M, vonMangoldt n * f n ≤ (Real.log 4 + 4) * ∑ n ∈ range M, f n := by
  have key : ∀ M : ℕ, ∑ n ∈ range M, vonMangoldt n * f n +
      ((Real.log 4 + 4) * M - ∑ n ∈ range M, vonMangoldt n) * f M ≤
      (Real.log 4 + 4) * ∑ n ∈ range M, f n := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hA : 0 ≤ (Real.log 4 + 4) * ((M + 1 : ℕ) : ℝ) -
          (∑ n ∈ range M, vonMangoldt n + vonMangoldt M) := by
        have := Chebyshev.sum_range_vonMangoldt_le (M + 1)
        rw [sum_range_succ] at this
        linarith
      have hmono : f (M + 1) ≤ f M := hf (Nat.le_succ M)
      have hprod := mul_le_mul_of_nonneg_left hmono hA
      rw [sum_range_succ (fun n => vonMangoldt n * f n), sum_range_succ (fun n => vonMangoldt n),
        sum_range_succ f]
      push_cast at hA hprod ⊢
      nlinarith [hprod, ih]
  have h := key M
  have hslack : 0 ≤ ((Real.log 4 + 4) * M - ∑ n ∈ range M, vonMangoldt n) * f M :=
    mul_nonneg (by linarith [Chebyshev.sum_range_vonMangoldt_le M]) (hf0 M)
  linarith

/-- The tail `λ(n)`, `n > 8N`. -/
noncomputable def tailF (N n : ℕ) : ℝ := if 8 * N < n then lam N n else 0

theorem tailF_nonneg (N n : ℕ) : 0 ≤ tailF N n := by
  unfold tailF
  split_ifs
  · exact lam_nonneg N n
  · exact le_rfl

theorem η_le_exp {t : ℝ} (ht : 14 ≤ t) : η t ≤ Real.exp (-7 * t) := by
  unfold η
  apply Real.exp_le_exp.mpr
  nlinarith

theorem eight_N_eq {N : ℕ} : (8 * N : ℝ) = 14 * x N := by
  unfold x nu
  ring

/-- The geometric part: `∑_{n < M} r^{max(n,K)} ≤ K r^K + r^K/(1 - r)`. -/
theorem sum_pow_max_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K M : ℕ) :
    ∑ n ∈ range M, r ^ (max n K) ≤ K * r ^ K + r ^ K / (1 - r) := by
  have hpt : ∀ n ∈ range M, r ^ (max n K) ≤
      (if n < K then r ^ K else 0) + (if K ≤ n then r ^ n else 0) := by
    intro n _
    by_cases h : n < K
    · rw [max_eq_right h.le, ite_eq_left h, ite_eq_right (by omega), add_zero]
    · rw [max_eq_left (by omega), ite_eq_right h, ite_eq_left (by omega), zero_add]
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib]
  gcongr
  · rw [← sum_filter, sum_const, nsmul_eq_mul]
    gcongr
    have : (range M).filter (fun n => n < K) ⊆ range K := by
      intro n hn
      simp only [mem_filter, mem_range] at hn ⊢
      exact hn.2
    exact_mod_cast (card_le_card this).trans (card_range K).le
  · rw [← sum_filter]
    have : (range M).filter (fun n => K ≤ n) = Ico K M := by
      ext n
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    rw [this]
    exact geom_sum_Ico_le_of_lt_one hr0 hr1

/-- **The tail.** `∑_{8N < n < M} λ(n) ≤ (log 4 + 4) e^{-98} (8N + 2 + x/7)`. -/
theorem sum_tailF_le {N : ℕ} (hN : 0 < N) (M : ℕ) :
    ∑ n ∈ range M, tailF N n ≤
      (Real.log 4 + 4) * (Real.exp (-98) * (8 * N + 2 + x N / 7)) := by
  have hx : 0 < x N := x_pos hN
  set r := Real.exp (-7 / x N) with hr
  set K := 8 * N + 1 with hK
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    rw [hr, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (div_neg_of_neg_of_pos (by norm_num) hx)
  have hrpow : ∀ n : ℕ, r ^ n = Real.exp (-7 * n / x N) := by
    intro n
    rw [hr, ← Real.exp_natCast_mul]
    congr 1
    ring
  have hpt : ∀ n, tailF N n ≤ vonMangoldt n * r ^ (max n K) := by
    intro n
    unfold tailF lam
    split_ifs with h
    · rw [max_eq_left (by omega), hrpow]
      apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
      have h14 : 14 ≤ (n : ℝ) / x N := by
        rw [le_div_iff₀ hx]
        have h1 : (8 * N : ℝ) + 1 ≤ n := by exact_mod_cast h
        linarith [eight_N_eq (N := N)]
      calc η (n / x N) ≤ Real.exp (-7 * (n / x N)) := η_le_exp h14
        _ = Real.exp (-7 * n / x N) := by ring_nf
    · exact mul_nonneg vonMangoldt_nonneg (pow_nonneg hr0 _)
  have hanti : Antitone (fun n => r ^ (max n K)) := by
    intro a b hab
    exact pow_le_pow_of_le_one hr0 hr1.le (max_le_max hab le_rfl)
  have hrK : r ^ K ≤ Real.exp (-98) := by
    rw [hrpow]
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ hx]
    have h1 : ((K : ℕ) : ℝ) = 8 * N + 1 := by rw [hK]; push_cast; ring
    rw [h1]
    linarith [eight_N_eq (N := N)]
  have hgeom : 1 / (1 - r) ≤ 1 + x N / 7 := by
    have hs : 0 < 7 / x N := by positivity
    have h1 : 7 / x N + 1 ≤ Real.exp (7 / x N) := Real.add_one_le_exp _
    have h2 : r * Real.exp (7 / x N) = 1 := by
      rw [hr, ← Real.exp_add]
      simp [neg_div]
    have h3 : r * (x N + 7) ≤ x N := by
      have : r * (7 / x N + 1) ≤ 1 := by nlinarith
      have h4 : r * (x N + 7) = (r * (7 / x N + 1)) * x N := by field_simp; ring
      rw [h4]
      nlinarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hc : 0 ≤ Real.log 4 + 4 := by linarith [log_four_nonneg]
  calc ∑ n ∈ range M, tailF N n ≤ ∑ n ∈ range M, vonMangoldt n * r ^ (max n K) :=
        sum_le_sum fun n _ => hpt n
    _ ≤ (Real.log 4 + 4) * ∑ n ∈ range M, r ^ (max n K) :=
        sum_vonMangoldt_mul_le _ hanti (fun n => pow_nonneg hr0 _) M
    _ ≤ (Real.log 4 + 4) * (K * r ^ K + r ^ K / (1 - r)) := by
        gcongr
        exact sum_pow_max_le hr0 hr1 K M
    _ ≤ (Real.log 4 + 4) * (Real.exp (-98) * (8 * N + 2 + x N / 7)) := by
        gcongr
        have hK' : ((K : ℕ) : ℝ) = 8 * N + 1 := by rw [hK]; push_cast; ring
        have hpK : 0 ≤ r ^ K := pow_nonneg hr0 _
        have h5 : r ^ K / (1 - r) ≤ r ^ K * (1 + x N / 7) := by
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left hgeom hpK
        rw [hK']
        have h6 : 0 ≤ 1 + x N / 7 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hrK h6]

theorem summable_tailF {N : ℕ} (hN : 0 < N) : Summable (tailF N) :=
  summable_of_sum_range_le (tailF_nonneg N) (sum_tailF_le hN)

theorem summable_lam {N : ℕ} (hN : 0 < N) : Summable (lam N) := by
  have h2 : Summable (fun n => if n ≤ 8 * N then lam N n else 0) := by
    apply summable_of_ne_finset_zero (s := range (8 * N + 1))
    intro n hn
    rw [mem_range] at hn
    rw [ite_eq_right (by omega)]
  refine ((summable_tailF hN).add h2).congr fun n => ?_
  unfold tailF
  by_cases h : 8 * N < n
  · rw [ite_eq_left h, ite_eq_right (by omega), add_zero]
  · rw [ite_eq_right h, ite_eq_left (by omega), zero_add]

/-- `B(N) = ∑_{n ∉ P(N)} λ(n)`. -/
noncomputable def Bsum (N : ℕ) : ℝ := ∑' n, if n ∈ P N then 0 else lam N n

theorem summable_Bterm {N : ℕ} (hN : 0 < N) :
    Summable (fun n => if n ∈ P N then 0 else lam N n) := by
  refine (summable_lam hN).of_nonneg_of_le (fun n => ?_) (fun n => ?_)
  · split_ifs
    · exact le_rfl
    · exact lam_nonneg N n
  · split_ifs
    · exact lam_nonneg N n
    · exact le_rfl

theorem hasSum_Bterm {N : ℕ} (hN : 0 < N) :
    HasSum (fun n => if n ∈ P N then 0 else lam N n) (Bsum N) :=
  (summable_Bterm hN).hasSum

/-- `log u ≤ u log u₀/u₀` for `u ≥ u₀` when `log u₀ ≥ 1`. -/
theorem log_le_mul_of_le {u u0 : ℝ} (hu0 : 0 < u0) (h1 : 1 ≤ Real.log u0) (hu : u0 ≤ u) :
    Real.log u ≤ u * Real.log u0 / u0 := by
  have hu' : 0 < u := lt_of_lt_of_le hu0 hu
  set t := u / u0 with ht
  have ht1 : 1 ≤ t := by rw [ht, le_div_iff₀ hu0]; linarith
  have hlog : Real.log u = Real.log u0 + Real.log t := by
    rw [ht, Real.log_div hu'.ne' hu0.ne']
    ring
  have hlt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have heq : u * Real.log u0 / u0 = t * Real.log u0 := by rw [ht]; field_simp
  rw [hlog, heq]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr h1)]

/-- **The mass outside `P(N)`**: `B(N) ≤ x/10^14` for `N ≥ 10^36`. -/
theorem Bsum_le {N : ℕ} (hN : 10 ^ 36 ≤ N) : Bsum N ≤ x N / 10 ^ 14 := by
  have hN0 : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hNr : (10 : ℝ) ^ 36 ≤ N := by exact_mod_cast hN
  have hx : 0 < x N := x_pos hN0
  have hxN : x N = 4 * N / 7 := by unfold x nu; ring
  set sx := Real.sqrt (x N) with hsx
  set s := ⌊sx⌋₊ with hs
  set f1 : ℕ → ℝ := fun n => if n ∈ range (s + 1) then vonMangoldt n else 0 with hf1
  set f2 : ℕ → ℝ := fun n =>
    if n ∈ (Ioc 0 (8 * N)).filter (fun n => ¬ n.Prime) then vonMangoldt n else 0 with hf2
  have hpt : ∀ n, (if n ∈ P N then 0 else lam N n) ≤ f1 n + f2 n + tailF N n := by
    intro n
    have h1 : 0 ≤ f1 n := by
      simp only [hf1]; split_ifs
      · exact vonMangoldt_nonneg
      · exact le_rfl
    have h2 : 0 ≤ f2 n := by
      simp only [hf2]; split_ifs
      · exact vonMangoldt_nonneg
      · exact le_rfl
    have h3 := tailF_nonneg N n
    by_cases hP : n ∈ P N
    · rw [ite_eq_left hP]; linarith
    rw [ite_eq_right hP]
    by_cases ht : 8 * N < n
    · have : tailF N n = lam N n := by unfold tailF; rw [ite_eq_left ht]
      linarith
    by_cases h0 : n = 0
    · subst h0
      have : lam N 0 = 0 := by simp [lam]
      linarith
    have hl := lam_le N n
    by_cases hp : n.Prime
    · have hle : (n : ℝ) ≤ sx := by
        by_contra hlt
        replace hlt := not_le.mp hlt
        exact hP (by simp only [P, mem_filter, mem_range]; exact ⟨by omega, hp, hlt⟩)
      have : f1 n = vonMangoldt n := by
        simp only [hf1]
        rw [ite_eq_left]
        rw [mem_range, Nat.lt_succ_iff, hs]
        exact Nat.le_floor hle
      linarith
    · have : f2 n = vonMangoldt n := by
        simp only [hf2]
        rw [ite_eq_left]
        simp only [mem_filter, mem_Ioc]
        exact ⟨⟨Nat.pos_of_ne_zero h0, by omega⟩, hp⟩
      linarith
  have hs1 : HasSum f1 (∑ n ∈ range (s + 1), vonMangoldt n) := by
    have h : HasSum f1 (∑ n ∈ range (s + 1), f1 n) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => by simp only [hf1]; rw [ite_eq_right hn])
    convert h using 1
    exact sum_congr rfl fun n hn => by simp only [hf1]; rw [ite_eq_left hn]
  have hs2 : HasSum f2 (∑ n ∈ (Ioc 0 (8 * N)).filter (fun n => ¬ n.Prime), vonMangoldt n) := by
    have h : HasSum f2 (∑ n ∈ (Ioc 0 (8 * N)).filter (fun n => ¬ n.Prime), f2 n) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => by simp only [hf2]; rw [ite_eq_right hn])
    convert h using 1
    exact sum_congr rfl fun n hn => by simp only [hf2]; rw [ite_eq_left hn]
  have hs3 := (summable_tailF hN0).hasSum
  have hB := hasSum_le hpt (hasSum_Bterm hN0) ((hs1.add hs2).add hs3)
  -- the three pieces
  have hc : Real.log 4 + 4 ≤ 54 / 10 := by linarith [log_four_lt]
  have hc0 : 0 ≤ Real.log 4 + 4 := by linarith [log_four_nonneg]
  have hsx0 : 0 ≤ sx := Real.sqrt_nonneg _
  have hsxx : sx * sx = x N := Real.mul_self_sqrt hx.le
  have hsx1 : (75 : ℝ) * 10 ^ 16 ≤ sx := by
    rw [hsx, Real.le_sqrt (by positivity) hx.le]
    rw [hxN]
    nlinarith
  have hP1 : ∑ n ∈ range (s + 1), vonMangoldt n ≤ x N / 10 ^ 16 := by
    have h := Chebyshev.sum_range_vonMangoldt_le (s + 1)
    have hfl : (s : ℝ) ≤ sx := Nat.floor_le hsx0
    push_cast at h
    have h' : (Real.log 4 + 4) * ((s : ℝ) + 1) ≤ 54 / 10 * (sx + 1) := by
      apply mul_le_mul hc (by linarith) (by positivity) (by norm_num)
    rw [← hsxx]
    nlinarith
  have hP2 : ∑ n ∈ (Ioc 0 (8 * N)).filter (fun n => ¬ n.Prime), vonMangoldt n ≤
      x N / (4 * 10 ^ 14) := by
    have h8 : (1 : ℝ) ≤ ((8 * N : ℕ) : ℝ) := by
      push_cast; nlinarith
    have hfl : ⌊((8 * N : ℕ) : ℝ)⌋₊ = 8 * N := Nat.floor_natCast _
    have h := Chebyshev.psi_sub_theta_le h8
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, hfl] at h
    refine h.trans ?_
    set u := Real.sqrt ((8 * N : ℕ) : ℝ) with hu
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have huu : u * u = ((8 * N : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
    have hu1 : (2 : ℝ) ^ 60 ≤ u := by
      rw [hu, Real.le_sqrt (by positivity) (by positivity)]
      push_cast
      nlinarith
    have hlog8 : Real.log ((8 * N : ℕ) : ℝ) = 2 * Real.log u := by
      rw [← huu, Real.log_mul (by positivity) (by positivity)]
      ring
    have hL : Real.log ((2 : ℝ) ^ 60) = 60 * Real.log 2 := by
      rw [Real.log_pow]
      push_cast
      ring
    have hL1 : 1 ≤ Real.log ((2 : ℝ) ^ 60) := by rw [hL]; linarith [log_two_gt']
    have hlogu := log_le_mul_of_le (by positivity) hL1 hu1
    rw [hL] at hlogu
    have h2 : 2 * u * (2 * Real.log u) ≤ 4 * (u * u) * (60 * Real.log 2) / 2 ^ 60 := by
      have : 4 * (u * u) * (60 * Real.log 2) / 2 ^ 60 = 4 * u * (u * (60 * Real.log 2) / 2 ^ 60)
        := by ring
      rw [this]
      nlinarith
    rw [hlog8]
    refine h2.trans ?_
    rw [huu]
    push_cast
    have hl2 := log_two_lt'
    rw [div_le_div_iff₀ (by positivity) (by positivity), hxN]
    nlinarith
  have hP3 : ∑' n, tailF N n ≤ x N / 10 ^ 30 := by
    refine (Real.tsum_le_of_sum_range_le (tailF_nonneg N) (sum_tailF_le hN0)).trans ?_
    have he : Real.exp (-98) ≤ 1 / 10 ^ 40 := by
      have := exp_neg_nat_le 98 (c := 10 ^ 40) (by positivity) (by norm_num)
      simpa using this
    have h8 : (8 * N : ℝ) + 2 + x N / 7 ≤ 15 * x N := by
      rw [eight_N_eq]
      have : (2 : ℝ) ≤ x N := by rw [hxN]; nlinarith
      linarith
    have he0 : 0 ≤ Real.exp (-98) := (Real.exp_pos _).le
    calc (Real.log 4 + 4) * (Real.exp (-98) * (8 * N + 2 + x N / 7))
        ≤ (54 / 10) * ((1 / 10 ^ 40) * (15 * x N)) := by
          apply mul_le_mul hc _ (by positivity) (by norm_num)
          exact mul_le_mul he h8 (by positivity) (by norm_num)
      _ ≤ x N / 10 ^ 30 := by
          rw [div_eq_mul_one_div]
          nlinarith
  linarith

end TwoPrimesSquare
