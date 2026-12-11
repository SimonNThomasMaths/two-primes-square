module

public import TwoPrimesSquare.CircleMethod.MajorArc.Arcs
public import TwoPrimesSquare.CircleMethod.MajorArc.SApprox
public import TwoPrimesSquare.CircleMethod.MajorArc.TApprox
public import TwoPrimesSquare.CircleMethod.MajorArc.Singular
public import TwoPrimesSquare.CircleMethod.MajorArc.LocalBound

/-!
# The major arcs

**Theorem** (`major_arc_estimate`). For `N ≥ 10^36`,
`|Re ∫_𝔐 F − 𝔖_{r₀}(N) x X j(ν)| ≤ x X/100`, assuming `HelfgottMajorArcsStatement`.

Everything in this file and in `MajorArc/` is proved.

## Proof

Write `α = a/q + β` on the arc around `a/q`, with `|β| ≤ L_q` (`L_q = δ₀ r₀/(2qx)` for odd
`q ≤ r₀`, `δ₀ r₀/(qx)` for even `q ≤ 2r₀`).

1. **Decomposition** (`MajorArc/Arcs.lean`, `Imaj_eq_sum`). For `N ≥ 10^36` the arcs are
   disjoint, and `∫_𝔐 F = ∑_{q ∈ Qset} ∑_{(a,q)=1} ∫_{−L_q}^{L_q} F(a/q + β) dβ`.
2. **`S` on the arcs** (`MajorArc/SApprox.lean`, `S_approx`, from Helfgott's Theorem 1.1).
   With `E(a) = S(a/q + β) − (μ(q)/φ(q)) S₀(β)`:
   `∑_a |E(a)| ≤ φ(q) εS x` and `∑_a |E(a)|² ≤ 2φ(q) (εS x)²`, `εS = 10^{-12}`.
   The character expansion and its orthogonality relations are in `MajorArc/Characters.lean`;
   the mass of `Λ(n) η(n/x)` off `P(N)` (`≤ x/10^14`) is in `MajorArc/PrimeTail.lean`.
3. **`T` on the arcs** (`MajorArc/TApprox.lean`, from `TBound/ClassSum.lean`).
   `|T(a/q + β) − (G(a,q)/q) X F(βN)| ≤ 3·10^7`.
4. **Main term.** Summed over `a`, the main terms give `A_N(q) J(L_q)`, and
   `∑_q A_N(q) = 𝔖_{r₀}(N)` (`sum_A_eq_SS`, `LocalFactors.lean`), with
   `|A_N(q)| q² ≤ 3326` (`MajorArc/LocalBound.lean`).
5. **Singular integral** (`MajorArc/Gauss.lean`, `MajorArc/Singular.lean`).
   `J(∞) = x X j(ν)` by Fourier inversion, and `|J(L) − J(∞)| ≤ X/(4NL²)`.
6. **Errors.** Completing `J` costs at most `3·10^{-4} x X`; the arc errors
   (`norm_arc_error_le`, `arc_sum_bound`) cost at most `42·10^{-4} x X`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TwoPrimesSquare

open Finset

/-- The error on one arc: `S²Tu − M_S²M_Tu`, with `‖T‖ ≤ X₀`, `‖T − M_T‖ ≤ E_T`,
`‖M_S‖ ≤ m`. -/
theorem norm_arc_error_le {s ms t mt u : ℂ} (hu : ‖u‖ = 1) {X0 ET m : ℝ}
    (ht : ‖t‖ ≤ X0) (hmt : ‖t - mt‖ ≤ ET) (hms : ‖ms‖ ≤ m) :
    ‖s ^ 2 * t * u - ms ^ 2 * mt * u‖ ≤
      ‖s - ms‖ ^ 2 * X0 + 2 * m * X0 * ‖s - ms‖ + m ^ 2 * ET := by
  have hid : s ^ 2 * t * u - ms ^ 2 * mt * u =
      ((s - ms) * ((s - ms) + 2 * ms) * t + ms ^ 2 * (t - mt)) * u := by ring
  rw [hid, norm_mul, hu, mul_one]
  have hE := norm_nonneg (s - ms)
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hms
  have hET : 0 ≤ ET := (norm_nonneg _).trans hmt
  have h2 : ‖s - ms + 2 * ms‖ ≤ ‖s - ms‖ + 2 * m := by
    calc ‖s - ms + 2 * ms‖ ≤ ‖s - ms‖ + ‖2 * ms‖ := norm_add_le _ _
      _ = ‖s - ms‖ + 2 * ‖ms‖ := by rw [norm_mul]; norm_num
      _ ≤ ‖s - ms‖ + 2 * m := by linarith
  calc ‖(s - ms) * ((s - ms) + 2 * ms) * t + ms ^ 2 * (t - mt)‖
      ≤ ‖(s - ms) * ((s - ms) + 2 * ms) * t‖ + ‖ms ^ 2 * (t - mt)‖ := norm_add_le _ _
    _ ≤ ‖s - ms‖ * (‖s - ms‖ + 2 * m) * X0 + m ^ 2 * ET := by
        rw [norm_mul, norm_mul, norm_mul, norm_pow]
        apply add_le_add
        · exact mul_le_mul (mul_le_mul_of_nonneg_left h2 hE) ht (norm_nonneg _)
            (mul_nonneg hE (by linarith))
        · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hms 2) hmt (norm_nonneg _)
            (by positivity)
    _ = ‖s - ms‖ ^ 2 * X0 + 2 * m * X0 * ‖s - ms‖ + m ^ 2 * ET := by ring

/-- The arithmetic of the error sum over one modulus. -/
theorem arc_sum_bound {φ x X SE SE2 : ℝ} (hφ1 : 1 ≤ φ) (hφ : φ ≤ 300000) (hx : 0 < x)
    (hX : 10 ^ 18 ≤ X) (hSE : SE ≤ φ * (εS * x)) (hSE2 : SE2 ≤ 2 * φ * (εS * x) ^ 2) :
    X * SE2 + 2 * (2 * x / φ) * X * SE + φ * ((2 * x / φ) ^ 2 * (3 * 10 ^ 7)) ≤
      125 / 10 ^ 12 * (x ^ 2 * X) := by
  have hφ0 : 0 < φ := by linarith
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hε : εS = 1 / 10 ^ 12 := rfl
  have t1 : X * SE2 ≤ 6 / 10 ^ 19 * (x ^ 2 * X) := by
    calc X * SE2 ≤ X * (2 * φ * (εS * x) ^ 2) := mul_le_mul_of_nonneg_left hSE2 hX0.le
      _ = 2 * φ * (x ^ 2 * X) / 10 ^ 24 := by rw [hε]; ring
      _ ≤ 2 * 300000 * (x ^ 2 * X) / 10 ^ 24 := by gcongr
      _ = 6 / 10 ^ 19 * (x ^ 2 * X) := by ring
  have t2 : 2 * (2 * x / φ) * X * SE ≤ 4 / 10 ^ 12 * (x ^ 2 * X) := by
    have h0 : 0 ≤ 2 * (2 * x / φ) * X := by positivity
    calc 2 * (2 * x / φ) * X * SE ≤ 2 * (2 * x / φ) * X * (φ * (εS * x)) :=
          mul_le_mul_of_nonneg_left hSE h0
      _ = 4 / 10 ^ 12 * (x ^ 2 * X) := by rw [hε]; field_simp; ring
  have t3 : φ * ((2 * x / φ) ^ 2 * (3 * 10 ^ 7)) ≤ 12 / 10 ^ 11 * (x ^ 2 * X) := by
    have h1 : φ * ((2 * x / φ) ^ 2 * (3 * 10 ^ 7)) = 12 * 10 ^ 7 * x ^ 2 / φ := by
      field_simp; ring
    rw [h1]
    have h2 : 12 * 10 ^ 7 * x ^ 2 / φ ≤ 12 * 10 ^ 7 * x ^ 2 := by
      apply div_le_self (by positivity) hφ1
    have h3 : 12 * 10 ^ 7 * x ^ 2 ≤ 12 / 10 ^ 11 * (x ^ 2 * X) := by
      have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
      nlinarith
    linarith
  have hx2X : 0 ≤ x ^ 2 * X := by positivity
  linarith

/-- **The major-arc estimate** for `N ≥ 10^36`: `|Re ∫_𝔐 F − 𝔖_{r₀}(N) x X j(ν)| ≤ x X/100`.

On the arc around `a/q`, `F = M_S² M_T e(−N·) + error` with `M_S = (μ(q)/φ(q)) S₀(β)` and
`M_T = (G(a,q)/q) X F(βN)`. Summed over `a`, the main terms give `A_N(q) J(L_q)`; summed over
`q`, `∑ A_N(q) = 𝔖_{r₀}(N)` (`sum_A_eq_SS`) and `J(∞) = x X j(ν)`. The errors are at most
`3·10^{-4} x X` (completing `J`) and `3·10^{-4} x X ∑ 1/q` (the arcs). -/
theorem major_arc_estimate (hMaj : HelfgottMajorArcsStatement) {N : ℕ} (hN : 10 ^ 36 ≤ N) :
    |(Imaj N).re - SS N * (x N * X N * jnu)| ≤ 1 / 100 * (x N * X N) := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNR' : (10 : ℝ) ^ 36 ≤ N := by exact_mod_cast hN
  have hx0 : 0 < x N := x_pos hN0
  have hxN : x N = 4 * N / 7 := by unfold x nu; ring
  have hX18 : (10 : ℝ) ^ 18 ≤ X N := by
    unfold X
    rw [Real.le_sqrt (by positivity) hNR.le]
    calc ((10 : ℝ) ^ 18) ^ 2 = (10 : ℝ) ^ 36 := by norm_num
      _ ≤ (N : ℝ) := hNR'
  have hX0 : 0 < X N := lt_of_lt_of_le (by positivity) hX18
  obtain ⟨Jinf, hJinf⟩ : ∃ J : ℂ, J = ((x N * X N * jnu : ℝ) : ℂ) := ⟨_, rfl⟩
  -- the coefficient of the main term on the arc `(q, a)`
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ → ℂ,
      c = fun q a => muphi q ^ 2 * (G a q / q * e (-(((a * N : ℕ) : ℝ) / q))) := ⟨_, rfl⟩
  have hA : ∀ q, ∑ a ∈ Res q, c q a = A N q := by
    intro q
    rw [hc]
    simp only
    rw [← mul_sum]
    unfold A muphi Res
    rw [div_pow]
  have hSS : ∑ q ∈ Qset, A N q = (SS N : ℂ) := by
    unfold Qset
    rw [sum_union disjoint_Qo_Qe]
    exact sum_A_eq_SS N
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℕ → ℝ → ℂ,
      D = fun (q a : ℕ) (β : ℝ) => F N ((a : ℝ) / q + β) - c q a * Mterm N β := ⟨_, rfl⟩
  have hDcont : ∀ q a : ℕ, Continuous (D q a) := by
    intro q a
    rw [hD]
    exact ((continuous_F N).comp (continuous_const.add continuous_id)).sub
      (continuous_const.mul (continuous_Mterm N))
  have harc : ∀ q a : ℕ, ∫ β in (-Lq N q)..(Lq N q), F N ((a : ℝ) / q + β) =
      c q a * Jarc N (Lq N q) + ∫ β in (-Lq N q)..(Lq N q), D q a β := by
    intro q a
    have h1 : IntervalIntegrable (fun β => F N ((a : ℝ) / q + β)) MeasureTheory.volume
        (-Lq N q) (Lq N q) :=
      ((continuous_F N).comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun β => c q a * Mterm N β) MeasureTheory.volume
        (-Lq N q) (Lq N q) :=
      (continuous_const.mul (continuous_Mterm N)).intervalIntegrable _ _
    rw [hD]
    simp only
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
    unfold Jarc
    ring
  have hdecomp : Imaj N - (SS N : ℂ) * Jinf =
      ∑ q ∈ Qset, A N q * (Jarc N (Lq N q) - Jinf) +
        ∑ q ∈ Qset, ∑ a ∈ Res q, ∫ β in (-Lq N q)..(Lq N q), D q a β := by
    have h1 : Imaj N = ∑ q ∈ Qset, (A N q * Jarc N (Lq N q) +
        ∑ a ∈ Res q, ∫ β in (-Lq N q)..(Lq N q), D q a β) := by
      rw [Imaj_eq_sum hN]
      refine sum_congr rfl fun q _ => ?_
      rw [sum_congr rfl fun a _ => harc q a, sum_add_distrib, ← sum_mul, hA]
    rw [h1, sum_add_distrib, ← hSS, sum_mul]
    simp only [mul_sub, sum_sub_distrib]
    ring
  -- completing the singular integral
  have hR1 : ‖∑ q ∈ Qset, A N q * (Jarc N (Lq N q) - Jinf)‖ ≤ 3 / 10 ^ 4 * (x N * X N) := by
    unfold Qset
    rw [sum_union disjoint_Qo_Qe]
    have heven : ∑ q ∈ Qe, A N q * (Jarc N (Lq N q) - Jinf) = 0 := by
      refine sum_eq_zero fun q hq => ?_
      obtain ⟨he, h1, -⟩ := mem_Qe hq
      rw [A_eq_zero_of_even N q (by omega) he, zero_mul]
    rw [heven, add_zero]
    have hterm : ∀ q ∈ Qo, ‖A N q * (Jarc N (Lq N q) - Jinf)‖ ≤
        3326 * (X N * x N ^ 2 / (4 * N * 600000 ^ 2)) := by
      intro q hq
      obtain ⟨ho, h1, h2⟩ := mem_Qo hq
      have hq0 : (0 : ℝ) < q := by exact_mod_cast h1
      have hq150 : (q : ℝ) ≤ 150000 := by exact_mod_cast h2
      have hL := Lq_odd (N := N) ho
      have hLpos : 0 < Lq N q := Lq_pos hN0 h1
      have hLN : 7 / 2 ≤ Lq N q * N := by
        rw [hL, hxN]
        rw [show 600000 / ((q : ℝ) * (4 * N / 7)) * N = 1050000 / q by field_simp; ring,
          le_div_iff₀ hq0]
        linarith
      have htail := Jarc_tail hN hLpos hLN
      have htail' : X N / (4 * N * Lq N q ^ 2) =
          (q : ℝ) ^ 2 * (X N * x N ^ 2 / (4 * N * 600000 ^ 2)) := by
        rw [hL]; field_simp
      rw [htail', ← hJinf] at htail
      have hAq := norm_A_mul_sq_le N hq
      rw [norm_mul]
      have hK : 0 ≤ X N * x N ^ 2 / (4 * N * 600000 ^ 2) := by positivity
      calc ‖A N q‖ * ‖Jarc N (Lq N q) - Jinf‖
          ≤ ‖A N q‖ * ((q : ℝ) ^ 2 * (X N * x N ^ 2 / (4 * N * 600000 ^ 2))) :=
            mul_le_mul_of_nonneg_left htail (norm_nonneg _)
        _ = (‖A N q‖ * (q : ℝ) ^ 2) * (X N * x N ^ 2 / (4 * N * 600000 ^ 2)) := by ring
        _ ≤ 3326 * (X N * x N ^ 2 / (4 * N * 600000 ^ 2)) :=
            mul_le_mul_of_nonneg_right hAq hK
    have hK : 0 ≤ 3326 * (X N * x N ^ 2 / (4 * N * 600000 ^ 2)) := by positivity
    calc ‖∑ q ∈ Qo, A N q * (Jarc N (Lq N q) - Jinf)‖
        ≤ ∑ q ∈ Qo, ‖A N q * (Jarc N (Lq N q) - Jinf)‖ := norm_sum_le _ _
      _ ≤ ∑ _q ∈ Qo, 3326 * (X N * x N ^ 2 / (4 * N * 600000 ^ 2)) := sum_le_sum hterm
      _ = Qo.card * (3326 * (X N * x N ^ 2 / (4 * N * 600000 ^ 2))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ 150000 * (3326 * (X N * x N ^ 2 / (4 * N * 600000 ^ 2))) :=
          mul_le_mul_of_nonneg_right card_Qo_le hK
      _ ≤ 3 / 10 ^ 4 * (x N * X N) := by
          rw [hxN]
          have hNX : 0 < (N : ℝ) * X N := by positivity
          rw [show 150000 * (3326 * (X N * (4 * (N : ℝ) / 7) ^ 2 / (4 * N * 600000 ^ 2))) =
              150000 * 3326 * 16 / (49 * 4 * 600000 ^ 2) * ((N : ℝ) * X N) by
                field_simp; ring,
            show 3 / 10 ^ 4 * (4 * (N : ℝ) / 7 * X N) = 3 / 10 ^ 4 * 4 / 7 * ((N : ℝ) * X N) by
                ring]
          exact mul_le_mul_of_nonneg_right (by norm_num) hNX.le
  -- the errors on the arcs
  have hR2q : ∀ q ∈ Qset, ‖∑ a ∈ Res q, ∫ β in (-Lq N q)..(Lq N q), D q a β‖ ≤
      3 / 10 ^ 4 * (x N * X N) * (1 / (q : ℝ)) := by
    intro q hq
    obtain ⟨hq1, hq3⟩ := mem_Qset hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have hLpos := Lq_pos hN0 hq1
    have hLle := Lq_le hN0 hq1
    have hφ1 : (1 : ℝ) ≤ Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq1
    have hφq : (Nat.totient q : ℝ) ≤ 300000 := by
      exact_mod_cast (Nat.totient_le q).trans hq3
    rw [← intervalIntegral.integral_finsetSum
      (fun a _ => (hDcont q a).intervalIntegrable _ _)]
    have hpt : ∀ β ∈ Set.uIoc (-Lq N q) (Lq N q),
        ‖∑ a ∈ Res q, D q a β‖ ≤ 125 / 10 ^ 12 * (x N ^ 2 * X N) := by
      intro β hβ
      have hβ' : |β| ≤ Lq N q := by
        rw [Set.uIoc_of_le (by linarith)] at hβ
        rw [abs_le]
        constructor <;> linarith [hβ.1, hβ.2]
      obtain ⟨hS1, hS2⟩ := S_approx hMaj hN hq hβ'
      have hms : ‖muphi q * S0 N β‖ ≤ 2 * x N / Nat.totient q := by
        rw [norm_mul]
        calc ‖muphi q‖ * ‖S0 N β‖ ≤ (1 / Nat.totient q) * (2 * x N) :=
              mul_le_mul (norm_muphi_le hq1) (norm_S0_le hN0 β) (norm_nonneg _) (by positivity)
          _ = 2 * x N / Nat.totient q := by ring
      have hpoint : ∀ a ∈ Res q, ‖D q a β‖ ≤
          ‖S N ((a : ℝ) / q + β) - muphi q * S0 N β‖ ^ 2 * X N +
            2 * (2 * x N / Nat.totient q) * X N * ‖S N ((a : ℝ) / q + β) - muphi q * S0 N β‖ +
              (2 * x N / Nat.totient q) ^ 2 * (3 * 10 ^ 7) := by
        intro a _
        have hF : F N ((a : ℝ) / q + β) = S N ((a : ℝ) / q + β) ^ 2 * T N ((a : ℝ) / q + β) *
            e (-((N : ℝ) * ((a : ℝ) / q + β))) := rfl
        have hM : c q a * Mterm N β = (muphi q * S0 N β) ^ 2 *
            (G a q / q * ((X N : ℂ) * Fk (β * N))) * e (-((N : ℝ) * ((a : ℝ) / q + β))) := by
          rw [hc]
          simp only
          unfold Mterm
          have he : e (-((N : ℝ) * ((a : ℝ) / q + β))) =
              e (-(((a * N : ℕ) : ℝ) / q)) * e (-((N : ℝ) * β)) := by
            rw [← e_add]; exact congrArg e (by push_cast; ring)
          rw [he]
          ring
        rw [hD]
        simp only
        rw [hF, hM]
        exact norm_arc_error_le (norm_e _) (norm_T_le N _) (T_approx hN hq a hβ') hms
      have hsum := sum_le_sum hpoint
      have hsplit : ∑ a ∈ Res q, (‖S N ((a : ℝ) / q + β) - muphi q * S0 N β‖ ^ 2 * X N +
            2 * (2 * x N / Nat.totient q) * X N * ‖S N ((a : ℝ) / q + β) - muphi q * S0 N β‖ +
              (2 * x N / Nat.totient q) ^ 2 * (3 * 10 ^ 7)) =
          X N * ∑ a ∈ Res q, ‖S N ((a : ℝ) / q + β) - muphi q * S0 N β‖ ^ 2 +
            2 * (2 * x N / Nat.totient q) * X N *
              ∑ a ∈ Res q, ‖S N ((a : ℝ) / q + β) - muphi q * S0 N β‖ +
            Nat.totient q * ((2 * x N / Nat.totient q) ^ 2 * (3 * 10 ^ 7)) := by
        rw [sum_add_distrib, sum_add_distrib, sum_const, card_Res, nsmul_eq_mul, ← mul_sum,
          ← sum_mul]
        ring
      rw [hsplit] at hsum
      have hb := arc_sum_bound hφ1 hφq hx0 hX18 hS1 hS2
      calc ‖∑ a ∈ Res q, D q a β‖ ≤ ∑ a ∈ Res q, ‖D q a β‖ := norm_sum_le _ _
        _ ≤ _ := hsum
        _ ≤ 125 / 10 ^ 12 * (x N ^ 2 * X N) := hb
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
    rw [show |Lq N q - -Lq N q| = 2 * Lq N q by rw [abs_of_pos (by linarith)]; ring]
    have hC : 0 ≤ 125 / 10 ^ 12 * (x N ^ 2 * X N) := by positivity
    calc 125 / 10 ^ 12 * (x N ^ 2 * X N) * (2 * Lq N q)
        ≤ 125 / 10 ^ 12 * (x N ^ 2 * X N) * (2 * (1200000 / (q * x N))) := by gcongr
      _ = 3 / 10 ^ 4 * (x N * X N) * (1 / (q : ℝ)) := by field_simp; ring
  have hR2 : ‖∑ q ∈ Qset, ∑ a ∈ Res q, ∫ β in (-Lq N q)..(Lq N q), D q a β‖ ≤
      42 / 10 ^ 4 * (x N * X N) := by
    calc ‖∑ q ∈ Qset, ∑ a ∈ Res q, ∫ β in (-Lq N q)..(Lq N q), D q a β‖
        ≤ ∑ q ∈ Qset, ‖∑ a ∈ Res q, ∫ β in (-Lq N q)..(Lq N q), D q a β‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ Qset, 3 / 10 ^ 4 * (x N * X N) * (1 / (q : ℝ)) := sum_le_sum hR2q
      _ = 3 / 10 ^ 4 * (x N * X N) * ∑ q ∈ Qset, (1 / (q : ℝ)) := by rw [mul_sum]
      _ ≤ 3 / 10 ^ 4 * (x N * X N) * 14 :=
          mul_le_mul_of_nonneg_left sum_inv_Qset_le (by positivity)
      _ = 42 / 10 ^ 4 * (x N * X N) := by ring
  -- conclusion
  have hre : (Imaj N).re - SS N * (x N * X N * jnu) = (Imaj N - (SS N : ℂ) * Jinf).re := by
    rw [hJinf, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re]
  rw [hre]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [hdecomp]
  refine (norm_add_le _ _).trans ?_
  have hxX : 0 ≤ x N * X N := by positivity
  linarith

end TwoPrimesSquare
