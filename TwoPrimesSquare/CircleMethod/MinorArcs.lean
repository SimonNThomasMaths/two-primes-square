module

public import TwoPrimesSquare.CircleMethod.ArcSummation
public import TwoPrimesSquare.CircleMethod.TBound.SupBound
public import TwoPrimesSquare.CircleMethod.MinorNumerics

/-!
# The minor arcs

**Target.** For `N ≥ 10^36`, `‖∫_𝔪 F‖ ≤ x X/10` (`minor_arc_estimate`).

## Proof

`norm_Imin_le_explicit` bounds `‖∫_𝔪 F‖` explicitly. For any `1 ≤ Q ≤ X` and levels
`r₀ = r_0 ≤ r_1 ≤ … ≤ r_K` admissible for Helfgott's large sieve,
`‖∫_𝔪 F‖ ≤ log(8N) · log 4 · (x√π/2) ·
  (X/(2√r_K) + E(X, Q) + ∑_{k<K} H(r_{k+1}) (X/(2√r_k) − X/(2√r_{k+1})))`,
where `H(r) = (log 2r + 1.36)/(log 2Q' + 1.3325)`, `Q' = √(x/(2δ₀))` and `E = supErr`.
Its ingredients are:
* `norm_Imin_le_of_sup_bound` (`ArcSummation.lean`): Parseval, the prime mass bound from
  `θ(n) ≤ n log 4`, summation by parts over the shells `𝔐_{k+1} \ 𝔐_k`, and
  `HelfgottLargeSieveStatement`;
* `norm_T_le_off_major` (`TBound/SupBound.lean`): `‖T(α)‖ ≤ X/(2√r) + E(X, Q)` for
  `α ∉ 𝔐_{δ₀,r}`, with explicit constants.

`minor_arc_estimate` then takes `ℓ = log N ≥ 82`, `Q = X^{2/3}`, and the grid
`r_k = r₀ (41/40)^{2k}` up to the last level `≤ N^{1/4}`. In units of `x X` the three terms
are at most `0.0025` (top level), `0.024` (the error `E`) and `0.055` (the sum, a
geometric series with linear weights). The total is `0.0815 ≤ 0.1`. Each bound is uniform
in `ℓ ≥ 82` because `(ℓ + a) e^{-bℓ}` decreases once `b(ℓ + a) ≥ 1`
(`MinorNumerics.lean`).

Everything in this file is proved.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TwoPrimesSquare

open Finset

/-- **The minor arcs, explicitly.** The sup bound `norm_T_le_off_major` inserted into
`norm_Imin_le_of_sup_bound`. -/
theorem norm_Imin_le_explicit (hLS : HelfgottLargeSieveStatement) (N : ℕ) (hN : 0 < N)
    {Q : ℝ} (hQ1 : 1 ≤ Q) (hQX : Q ≤ X N) (K : ℕ) (r : ℕ → ℝ) (hr0 : r 0 = r₀)
    (hr : ∀ k, r k ≤ r (k + 1))
    (hadm : ∀ k, 1 ≤ k → k ≤ K → SieveAdmissible N (r k))
    (hH : ∀ k, 1 ≤ k → k ≤ K → 0 ≤ sieveRatio N (r k)) :
    ‖Imin N‖ ≤ Real.log (8 * N) * Real.log 4 * (x N * Real.sqrt Real.pi / 2) *
      (X N / (2 * Real.sqrt (r K)) + supErr (X N) Q +
        ∑ k ∈ range K, sieveRatio N (r (k + 1)) *
          (X N / (2 * Real.sqrt (r k)) - X N / (2 * Real.sqrt (r (k + 1))))) := by
  have hX : 0 < X N := lt_of_lt_of_le zero_lt_one (one_le_X hN)
  have hge : ∀ k, (r₀ : ℝ) ≤ r k := by
    intro k
    induction k with
    | zero => exact hr0.symm.le
    | succ k ih => exact ih.trans (hr k)
  have hrpos : ∀ k, 0 < r k := fun k =>
    lt_of_lt_of_le (by unfold r₀; norm_num) (hge k)
  have h := norm_Imin_le_of_sup_bound hLS N hN K r
    (fun k => X N / (2 * Real.sqrt (r k)) + supErr (X N) Q) hr0 hr
    (fun k => add_nonneg (by positivity) supErr_nonneg)
    (fun k => by
      show X N / (2 * Real.sqrt (r (k + 1))) + supErr (X N) Q ≤
        X N / (2 * Real.sqrt (r k)) + supErr (X N) Q
      have hs : 0 < Real.sqrt (r k) := Real.sqrt_pos.mpr (hrpos k)
      have hle : 2 * Real.sqrt (r k) ≤ 2 * Real.sqrt (r (k + 1)) := by
        gcongr
        exact hr k
      have h2 : (0 : ℝ) < 2 * Real.sqrt (r k) := by positivity
      linarith [div_le_div_of_nonneg_left hX.le h2 hle])
    (sup_bound_shells N hN hQ1 hQX K r hrpos) hadm hH
  have hsum : ∀ k, (X N / (2 * Real.sqrt (r k)) + supErr (X N) Q) -
      (X N / (2 * Real.sqrt (r (k + 1))) + supErr (X N) Q) =
        X N / (2 * Real.sqrt (r k)) - X N / (2 * Real.sqrt (r (k + 1))) := fun k => by ring
  simpa only [hsum] using h

/-- **The minor-arc estimate** for `N ≥ 10^36`: `‖∫_𝔪 F‖ ≤ x X/10`.

Take `ℓ = log N ≥ 82`, `Q = X^{2/3} = e^{ℓ/3}`, and the grid `r_k = r₀ (41/40)^{2k}` up to the
last level below `N^{1/4}`. Then, in units of `x X`, the top level contributes at most
`0.0025`, the error `E(X, Q)` at most `0.024`, and the sum over the grid at most `0.055`
(`num_gK`, `num_EA`, `num_EB`, `num_main`). -/
theorem minor_arc_estimate (hLS : HelfgottLargeSieveStatement) {N : ℕ} (hN : 10 ^ 36 ≤ N) :
    ‖Imin N‖ ≤ 1 / 10 * (x N * X N) := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  -- `ℓ = log N ≥ 82`
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ, ℓ = Real.log N := ⟨_, rfl⟩
  have hNexp : (N : ℝ) = Real.exp ℓ := by rw [hℓdef, Real.exp_log hNR]
  have hℓ : 82 ≤ ℓ := by
    rw [hℓdef, Real.le_log_iff_exp_le hNR]
    have h1 : Real.exp ((82 : ℕ) : ℝ) ≤ (27183 / 10000 : ℝ) ^ 82 := exp_nat_le 82
    have h2 : (10 : ℝ) ^ 36 ≤ N := by exact_mod_cast hN
    have h3 : (27183 / 10000 : ℝ) ^ 82 ≤ 10 ^ 36 := by norm_num
    push_cast at h1
    linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hXe : X N = Real.exp (1 / 2 * ℓ) := by
    unfold X; rw [hNexp, ← Real.exp_half]; congr 1; ring
  have hX0 : 0 < X N := by rw [hXe]; exact Real.exp_pos _
  have hXne : X N ≠ 0 := hX0.ne'
  have hx0 : 0 < x N := x_pos hN0
  have hl2 := log_two_lt'
  have hl2' := log_two_gt'
  -- `Q = X u = e^{ℓ/3}`, with `u = e^{-ℓ/6} ≤ 1/1000`
  obtain ⟨u, hu⟩ : ∃ u, u = Real.exp (-(1 / 6 * ℓ)) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; exact Real.exp_pos _
  have hu1 : u ≤ 1 / 1000 := by
    rw [hu]
    refine le_trans (Real.exp_le_exp.mpr
      (show -(1 / 6 * ℓ) ≤ -((13 : ℕ) : ℝ) by push_cast; linarith)) ?_
    exact (exp_neg_nat_le 13 (c := 440000) (by norm_num) (by norm_num)).trans (by norm_num)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = X N * u := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by
    rw [hQ, hXe, hu, ← Real.exp_add]; exact Real.one_le_exp (by linarith)
  have hQX : Q ≤ X N := by
    rw [hQ]
    calc X N * u ≤ X N * 1 := mul_le_mul_of_nonneg_left (by linarith) hX0.le
      _ = X N := mul_one _
  -- the grid `r_k = r₀ s^{2k}`, `s = 41/40`, up to `R = N^{1/4}`
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 41 / 40 := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; norm_num
  have hs1 : 1 ≤ s ^ 2 := by rw [hs]; norm_num
  obtain ⟨R, hR⟩ : ∃ R, R = Real.exp (1 / 4 * ℓ) := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; exact Real.exp_pos _
  have hr₀ : ((r₀ : ℕ) : ℝ) = 150000 := by unfold r₀; norm_num
  have hr₀0 : (0 : ℝ) < (r₀ : ℕ) := by rw [hr₀]; norm_num
  have hr₀R : ((r₀ : ℕ) : ℝ) ≤ R := by
    rw [hr₀, hR]
    refine le_trans ?_ (Real.exp_le_exp.mpr
      (show ((20 : ℕ) : ℝ) ≤ 1 / 4 * ℓ by push_cast; linarith))
    exact le_trans (by norm_num) (exp_nat_ge 20)
  obtain ⟨K, hK1, hK2⟩ := exists_nat_pow_near
    (show (1 : ℝ) ≤ R / (r₀ : ℕ) by rw [le_div_iff₀ hr₀0, one_mul]; exact hr₀R)
    (show (1 : ℝ) < s ^ 2 by rw [hs]; norm_num)
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, r = fun k => ((r₀ : ℕ) : ℝ) * (s ^ 2) ^ k := ⟨_, rfl⟩
  have hrk : ∀ k, r k = ((r₀ : ℕ) : ℝ) * (s ^ 2) ^ k := fun k => by rw [hr]
  have hr0 : r 0 = r₀ := by rw [hrk, pow_zero, mul_one]
  have hr_ge : ∀ k, ((r₀ : ℕ) : ℝ) ≤ r k := fun k => by
    rw [hrk]; exact le_mul_of_one_le_right hr₀0.le (one_le_pow₀ hs1)
  have hr_mono : ∀ k, r k ≤ r (k + 1) := fun k => by
    rw [hrk, hrk]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs1 (Nat.le_succ k)) hr₀0.le
  have hr_le : ∀ k ≤ K, r k ≤ r K := fun k hk => by
    rw [hrk, hrk]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs1 hk) hr₀0.le
  have hrK : r K ≤ R := by
    rw [hrk]; rw [le_div_iff₀ hr₀0] at hK1; linarith
  have hRK : R < r K * s ^ 2 := by
    rw [hrk, mul_assoc, ← pow_succ]
    rw [div_lt_iff₀ hr₀0] at hK2; linarith
  -- the denominator `D` of the sieve ratio
  have hx16 : x N / (2 * δ₀) = N / 28 := by unfold x nu δ₀; ring
  have hN28 : (0 : ℝ) < N / 28 := div_pos hNR (by norm_num)
  have hlam : Real.log (2 * Real.sqrt (x N / (2 * δ₀))) =
      Real.log 2 + (ℓ - Real.log 28) / 2 := by
    rw [hx16, Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hN28).ne', Real.log_sqrt hN28.le,
      Real.log_div hNR.ne' (by norm_num), ← hℓdef]
  have hlog28 : Real.log 28 ≤ 5 * Real.log 2 := by
    have h32 : Real.log 32 = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
    rw [← h32]; exact Real.log_le_log (by norm_num) (by norm_num)
  obtain ⟨D, hDdef⟩ : ∃ D, D = Real.log (2 * Real.sqrt (x N / (2 * δ₀))) + 13325 / 10000 :=
    ⟨_, rfl⟩
  have hD : ℓ / 2 ≤ D := by rw [hDdef, hlam]; linarith
  have hD0 : 0 < D := by linarith
  -- admissibility of the grid
  have hE41 : (11200000000 : ℝ) ≤ Real.exp (1 / 2 * ℓ) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr
      (show ((41 : ℕ) : ℝ) ≤ 1 / 2 * ℓ by push_cast; linarith))
    exact le_trans (by norm_num) (exp_nat_ge 41)
  have hadm : ∀ k, 1 ≤ k → k ≤ K → SieveAdmissible N (r k) := by
    intro k _ hk
    have hrR : r k ≤ R := (hr_le k hk).trans hrK
    have hrk0 := hr_ge k
    rw [hr₀] at hrk0
    unfold SieveAdmissible
    refine ⟨?_, ?_, ?_⟩
    · rw [show (10 : ℝ) ^ 5 = 100000 by norm_num]; linarith
    · rw [hx16]
      have h1 : (20000 * r k) ^ 2 ≤ (20000 * R) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h2 : (20000 * R) ^ 2 = 400000000 * Real.exp (1 / 2 * ℓ) := by
        rw [hR, mul_pow, sq (Real.exp _), ← Real.exp_add,
          show 1 / 4 * ℓ + 1 / 4 * ℓ = 1 / 2 * ℓ by ring]
        norm_num
      have h3 : (N : ℝ) = Real.exp (1 / 2 * ℓ) * Real.exp (1 / 2 * ℓ) := by
        rw [hNexp, ← Real.exp_add]; congr 1; ring
      rw [h3]
      rw [h2] at h1
      linarith [mul_le_mul_of_nonneg_left hE41 (Real.exp_pos (1 / 2 * ℓ)).le]
    · rw [Real.rpow_def_of_pos (mul_pos two_pos (Real.sqrt_pos.mpr (by rw [hx16]; exact hN28))),
        hlam]
      have h2R : 2 * r k ≤ Real.exp (Real.log 2 + 1 / 4 * ℓ) := by
        rw [Real.exp_add, Real.exp_log two_pos, ← hR]; linarith
      refine h2R.trans (Real.exp_le_exp.mpr ?_)
      linarith
  have hH : ∀ k, 1 ≤ k → k ≤ K → 0 ≤ sieveRatio N (r k) := by
    intro k _ _
    unfold sieveRatio
    have h1 : 1 ≤ 2 * r k := by have := hr_ge k; rw [hr₀] at this; linarith
    have h2 := Real.log_nonneg h1
    rw [← hDdef]
    exact div_nonneg (by linarith) hD0.le
  have hmain := norm_Imin_le_explicit hLS N hN0 hQ1 hQX K r hr0 hr_mono hadm hH
  -- the prefactor `P = log(8N) log 4 √π/2 ≤ 1.2287 (ℓ + 2.0795)`
  have hL4 : Real.log (8 * (N : ℝ)) = Real.log 8 + ℓ := by
    rw [Real.log_mul (by norm_num) hNR.ne', hℓdef]
  obtain ⟨P, hPdef⟩ : ∃ P, P = Real.log (8 * (N : ℝ)) * Real.log 4 * (Real.sqrt Real.pi / 2) :=
    ⟨_, rfl⟩
  have hc0 : 0 ≤ Real.log 4 * Real.sqrt Real.pi / 2 :=
    div_nonneg (mul_nonneg log_four_nonneg (Real.sqrt_nonneg _)) (by norm_num)
  have hP' : P = (Real.log 8 + ℓ) * (Real.log 4 * Real.sqrt Real.pi / 2) := by
    rw [hPdef, hL4]; ring
  have hP0 : 0 ≤ P := by
    rw [hP']; exact mul_nonneg (by linarith [log_eight_nonneg]) hc0
  have hP : P ≤ 12287 / 10000 * (ℓ + 20795 / 10000) := by
    rw [hP']
    calc (Real.log 8 + ℓ) * (Real.log 4 * Real.sqrt Real.pi / 2)
        ≤ (20795 / 10000 + ℓ) * (12287 / 10000) :=
          mul_le_mul (by linarith [log_eight_lt]) const_le hc0 (by linarith)
      _ = 12287 / 10000 * (ℓ + 20795 / 10000) := by ring
  -- (a) the top level: `X/(2√r_K) ≤ (41/80) X e^{-ℓ/8}`
  have hsqR : Real.sqrt R = Real.exp (1 / 8 * ℓ) := by
    rw [hR, ← Real.exp_half]; congr 1; ring
  have hrK0 : 0 ≤ r K := le_trans hr₀0.le (hr_ge K)
  have hsqrtK : Real.exp (1 / 8 * ℓ) < Real.sqrt (r K) * s := by
    rw [← hsqR, ← Real.sqrt_sq hs0.le, ← Real.sqrt_mul hrK0]
    exact Real.sqrt_lt_sqrt hR0.le hRK
  have hgK : X N / (2 * Real.sqrt (r K)) ≤ X N * (41 / 80 * Real.exp (-(1 / 8 * ℓ))) := by
    have hsK : 0 < Real.sqrt (r K) := Real.sqrt_pos.mpr (lt_of_lt_of_le hr₀0 (hr_ge K))
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ (Real.sqrt (r K) * s) * Real.exp (-(1 / 8 * ℓ)) := by
      have := mul_le_mul_of_nonneg_right hsqrtK.le (Real.exp_pos (-(1 / 8 * ℓ))).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    calc X N = X N * 1 := (mul_one _).symm
      _ ≤ X N * ((Real.sqrt (r K) * s) * Real.exp (-(1 / 8 * ℓ))) :=
          mul_le_mul_of_nonneg_left h1 hX0.le
      _ = X N * (41 / 80 * Real.exp (-(1 / 8 * ℓ))) * (2 * Real.sqrt (r K)) := by
          rw [hs]; ring
  have hPg : P * (X N / (2 * Real.sqrt (r K))) ≤ 1 / 400 * X N := by
    have hE0 : 0 ≤ X N * (41 / 80 * Real.exp (-(1 / 8 * ℓ))) :=
      mul_nonneg hX0.le (by positivity)
    calc P * (X N / (2 * Real.sqrt (r K)))
        ≤ P * (X N * (41 / 80 * Real.exp (-(1 / 8 * ℓ)))) := mul_le_mul_of_nonneg_left hgK hP0
      _ ≤ 12287 / 10000 * (ℓ + 20795 / 10000) * (X N * (41 / 80 * Real.exp (-(1 / 8 * ℓ)))) :=
          mul_le_mul_of_nonneg_right hP hE0
      _ = X N * (12287 / 10000 * ((ℓ + 20795 / 10000) * Real.exp (-(1 / 8 * ℓ))) * (41 / 80)) := by
          ring
      _ ≤ X N * (1 / 400) := mul_le_mul_of_nonneg_left (num_gK hℓ) hX0.le
      _ = 1 / 400 * X N := by ring
  -- (b) the error `E(X, Q) ≤ E_A + E_B`
  have hZ : X N ^ 2 / Q = Real.exp (2 / 3 * ℓ) := by
    rw [hQ, hXe, hu, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]; congr 1; ring
  have hlogXQ : Real.log (X N ^ 2 / Q) = 2 / 3 * ℓ := by rw [hZ, Real.log_exp]
  have hZ0 : 0 < Real.exp (2 / 3 * ℓ) := Real.exp_pos _
  have hXZ : X N ≤ Real.exp (2 / 3 * ℓ) / 1000 := by
    have h : X N = Real.exp (2 / 3 * ℓ) * u := by
      rw [hXe, hu, ← Real.exp_add]; congr 1; ring
    rw [h]
    calc Real.exp (2 / 3 * ℓ) * u ≤ Real.exp (2 / 3 * ℓ) * (1 / 1000) :=
          mul_le_mul_of_nonneg_left hu1 hZ0.le
      _ = Real.exp (2 / 3 * ℓ) / 1000 := by ring
  have hX2v : X N ^ 2 * Real.exp (-(1 / 3 * ℓ)) = Real.exp (2 / 3 * ℓ) := by
    rw [hXe, sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hEA : Q * (X N + Q) * Real.pi / X N + 4 * Real.pi * Q * (X N + Q) ^ 2 / X N ^ 2 +
      2 * Real.pi ^ 2 * Q ^ 3 / X N ^ 2 ≤ 1574 / 100 * Q := by
    have hid : Q * (X N + Q) * Real.pi / X N + 4 * Real.pi * Q * (X N + Q) ^ 2 / X N ^ 2 +
        2 * Real.pi ^ 2 * Q ^ 3 / X N ^ 2 =
          Q * (Real.pi * (1 + u) + 4 * Real.pi * (1 + u) ^ 2 + 2 * Real.pi ^ 2 * u ^ 2) := by
      rw [hQ]; field_simp
    rw [hid]
    have hπ := pi_lt'
    have hπ0 := Real.pi_pos
    have e1 : Real.pi * (1 + u) ≤ 31416 / 10000 * (1001 / 1000) :=
      mul_le_mul hπ.le (by linarith) (by linarith) (by norm_num)
    have hu2 : (1 + u) ^ 2 ≤ (1001 / 1000) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have e2 : Real.pi * (1 + u) ^ 2 ≤ 31416 / 10000 * (1001 / 1000) ^ 2 :=
      mul_le_mul hπ.le hu2 (by positivity) (by norm_num)
    have e3 : Real.pi ^ 2 * u ^ 2 ≤ (31416 / 10000) ^ 2 * (1 / 1000) ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ hπ0.le hπ.le 2) (pow_le_pow_left₀ hu0.le hu1 2)
        (by positivity) (by positivity)
    have hsum : Real.pi * (1 + u) + 4 * Real.pi * (1 + u) ^ 2 + 2 * Real.pi ^ 2 * u ^ 2 ≤
        1574 / 100 := by linarith
    calc Q * (Real.pi * (1 + u) + 4 * Real.pi * (1 + u) ^ 2 + 2 * Real.pi ^ 2 * u ^ 2)
        ≤ Q * (1574 / 100) := mul_le_mul_of_nonneg_left hsum (by linarith)
      _ = 1574 / 100 * Q := by ring
  obtain ⟨w, hwdef⟩ : ∃ w, w = 134 / 100 * (ℓ + 27 / 2) * Real.exp (-(1 / 3 * ℓ)) := ⟨_, rfl⟩
  have hEB : (1 + 2 * Real.pi) * Real.sqrt (9 * X N + 16 * X N ^ 2 / Q +
      (4 * X N + 2 * (X N ^ 2 / Q)) * (1 + Real.log (X N ^ 2 / Q))) ≤
        72832 / 10000 * (X N * Real.sqrt w) := by
    have hinner : 9 * X N + 16 * X N ^ 2 / Q +
        (4 * X N + 2 * (X N ^ 2 / Q)) * (1 + Real.log (X N ^ 2 / Q)) ≤ X N ^ 2 * w := by
      have e16 : 16 * X N ^ 2 / Q = 16 * (X N ^ 2 / Q) := by ring
      have hrhs : X N ^ 2 * w = 134 / 100 * (ℓ + 27 / 2) * Real.exp (2 / 3 * ℓ) := by
        rw [hwdef, ← hX2v]; ring
      rw [e16, hlogXQ, hZ, hrhs]
      linarith [mul_le_mul_of_nonneg_right hXZ hℓ0, mul_nonneg hZ0.le hℓ0, hX0]
    have hsq : Real.sqrt (X N ^ 2 * w) = X N * Real.sqrt w := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hX0.le]
    have hπ := pi_lt'
    calc (1 + 2 * Real.pi) * Real.sqrt (9 * X N + 16 * X N ^ 2 / Q +
          (4 * X N + 2 * (X N ^ 2 / Q)) * (1 + Real.log (X N ^ 2 / Q)))
        ≤ (1 + 2 * Real.pi) * Real.sqrt (X N ^ 2 * w) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinner) (by positivity)
      _ = (1 + 2 * Real.pi) * (X N * Real.sqrt w) := by rw [hsq]
      _ ≤ 72832 / 10000 * (X N * Real.sqrt w) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hX0.le (Real.sqrt_nonneg _))
  have hEsum : supErr (X N) Q ≤ 1574 / 100 * Q + 72832 / 10000 * (X N * Real.sqrt w) := by
    unfold supErr
    exact (max_le_max hEA hEB).trans (max_le_add_of_nonneg (by linarith)
      (mul_nonneg (by norm_num) (mul_nonneg hX0.le (Real.sqrt_nonneg _))))
  have hEBnum : 12287 / 10000 * (ℓ + 27 / 2) * (72832 / 10000) * Real.sqrt w ≤ 1 / 50 := by
    have ha : 0 ≤ 12287 / 10000 * (ℓ + 27 / 2) * (72832 / 10000) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by norm_num)
    have h := num_EB hℓ
    rw [← hwdef] at h
    rw [← Real.sqrt_sq ha, ← Real.sqrt_mul (sq_nonneg _)]
    calc Real.sqrt ((12287 / 10000 * (ℓ + 27 / 2) * (72832 / 10000)) ^ 2 * w)
        ≤ Real.sqrt ((1 / 50) ^ 2) := Real.sqrt_le_sqrt (h.trans (by norm_num))
      _ = 1 / 50 := Real.sqrt_sq (by norm_num)
  have hPE : P * supErr (X N) Q ≤ 6 / 250 * X N := by
    have hw0 : 0 ≤ Real.sqrt w := Real.sqrt_nonneg _
    have hb0 : 0 ≤ 1574 / 100 * Q + 72832 / 10000 * (X N * Real.sqrt w) :=
      add_nonneg (by linarith) (mul_nonneg (by norm_num) (mul_nonneg hX0.le hw0))
    have h1 : P * supErr (X N) Q ≤
        12287 / 10000 * (ℓ + 20795 / 10000) *
          (1574 / 100 * Q + 72832 / 10000 * (X N * Real.sqrt w)) :=
      (mul_le_mul_of_nonneg_left hEsum hP0).trans (mul_le_mul_of_nonneg_right hP hb0)
    have h2 : 12287 / 10000 * (ℓ + 20795 / 10000) *
        (1574 / 100 * Q + 72832 / 10000 * (X N * Real.sqrt w)) =
          X N * (12287 / 10000 * ((ℓ + 20795 / 10000) * u) * (1574 / 100)) +
            X N * (12287 / 10000 * (ℓ + 20795 / 10000) * (72832 / 10000) * Real.sqrt w) := by
      rw [hQ]; ring
    have h3 : 12287 / 10000 * ((ℓ + 20795 / 10000) * u) * (1574 / 100) ≤ 1 / 250 := by
      rw [hu]; exact num_EA hℓ
    have h4 : 12287 / 10000 * (ℓ + 20795 / 10000) * (72832 / 10000) * Real.sqrt w ≤ 1 / 50 := by
      refine le_trans ?_ hEBnum
      have : 12287 / 10000 * (ℓ + 20795 / 10000) * (72832 / 10000) ≤
          12287 / 10000 * (ℓ + 27 / 2) * (72832 / 10000) := by linarith
      exact mul_le_mul_of_nonneg_right this hw0
    rw [h2] at h1
    linarith [mul_le_mul_of_nonneg_left h3 hX0.le, mul_le_mul_of_nonneg_left h4 hX0.le]
  -- (c) the sum over the grid
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = Real.sqrt ((r₀ : ℕ) : ℝ) := ⟨_, rfl⟩
  have hc₀387 : 387 ≤ c₀ := by
    rw [hc₀, hr₀]; exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hc₀0 : 0 < c₀ := by linarith
  have hc₀ne : c₀ ≠ 0 := hc₀0.ne'
  have hDne : D ≠ 0 := hD0.ne'
  have hsq_r : ∀ k, Real.sqrt (r k) = c₀ * s ^ k := fun k => by
    rw [hrk, hc₀, ← pow_mul, mul_comm 2 k, pow_mul, Real.sqrt_mul hr₀0.le,
      Real.sqrt_sq (pow_nonneg hs0.le k)]
  have hlog_r : ∀ k, Real.log (2 * r (k + 1)) =
      Real.log (2 * ((r₀ : ℕ) : ℝ)) + 2 * Real.log s * ((k : ℝ) + 1) := fun k => by
    rw [hrk, ← mul_assoc, Real.log_mul (by positivity) (pow_ne_zero _ (pow_ne_zero _ hs0.ne')),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  obtain ⟨A, hAdef⟩ : ∃ A, A = Real.log (2 * ((r₀ : ℕ) : ℝ)) + 136 / 100 := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = 2 * Real.log s := ⟨_, rfl⟩
  have hterm : ∀ k, sieveRatio N (r (k + 1)) *
      (X N / (2 * Real.sqrt (r k)) - X N / (2 * Real.sqrt (r (k + 1)))) =
        X N / (82 * c₀ * D) * ((A + B * ((k : ℝ) + 1)) * (40 / 41) ^ k) := by
    intro k
    unfold sieveRatio
    rw [← hDdef, hlog_r, hsq_r, hsq_r, hAdef, hBdef, pow_succ, hs]
    have hp : (41 / 40 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have hw : (40 / 41 : ℝ) ^ k = ((41 / 40 : ℝ) ^ k)⁻¹ := by rw [← inv_pow]; norm_num
    rw [hw]
    field_simp
    ring
  have hA0 : 0 ≤ A := by
    have : 1 ≤ 2 * ((r₀ : ℕ) : ℝ) := by rw [hr₀]; norm_num
    rw [hAdef]; linarith [Real.log_nonneg this]
  have hB0 : 0 ≤ B := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ s by rw [hs]; norm_num)
    rw [hBdef]; linarith
  have hS : ∑ k ∈ range K, sieveRatio N (r (k + 1)) *
      (X N / (2 * Real.sqrt (r k)) - X N / (2 * Real.sqrt (r (k + 1)))) ≤
        X N / (82 * c₀ * D) * ((A * (1 - 40 / 41) + B) / (1 - 40 / 41) ^ 2) := by
    rw [sum_congr rfl fun k _ => hterm k, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_lin_geom_le hA0 hB0 (by norm_num) (by norm_num) K)
      (div_nonneg hX0.le (by positivity))
  have hSval : X N / (82 * c₀ * D) * ((A * (1 - 40 / 41) + B) / (1 - 40 / 41) ^ 2) =
      X N * (A + 41 * B) / (2 * c₀ * D) := by
    field_simp; ring
  have hA : A ≤ 19 * (6931471808 / 10000000000) + 136 / 100 := by
    have h19 : Real.log ((2 : ℝ) ^ 19) = 19 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have : Real.log (2 * ((r₀ : ℕ) : ℝ)) ≤ 19 * Real.log 2 := by
      rw [← h19]; exact Real.log_le_log (by positivity) (by rw [hr₀]; norm_num)
    rw [hAdef]; linarith
  have hB : B ≤ 2 / 40 := by
    have := Real.log_le_sub_one_of_pos hs0
    rw [hBdef]; rw [hs] at this ⊢; linarith
  have hPS : P * (X N * (A + 41 * B) / (2 * c₀ * D)) ≤ 11 / 200 * X N := by
    have hden : 0 < 2 * c₀ * D := by positivity
    rw [show P * (X N * (A + 41 * B) / (2 * c₀ * D)) = X N * (P * (A + 41 * B)) / (2 * c₀ * D) by
      ring, div_le_iff₀ hden]
    have hAB : A + 41 * B ≤ 1658 / 100 := by linarith
    have h1 : P * (A + 41 * B) ≤ 12287 / 10000 * (ℓ + 20795 / 10000) * (1658 / 100) :=
      mul_le_mul hP hAB (by linarith) (by linarith)
    have h2 : 774 * (ℓ / 2) ≤ 2 * c₀ * D := by
      linarith [mul_le_mul_of_nonneg_right hc₀387 hD0.le]
    have h3 := num_main hℓ
    have h4 : P * (A + 41 * B) ≤ 11 / 200 * (2 * c₀ * D) := by linarith
    calc X N * (P * (A + 41 * B)) ≤ X N * (11 / 200 * (2 * c₀ * D)) :=
          mul_le_mul_of_nonneg_left h4 hX0.le
      _ = 11 / 200 * X N * (2 * c₀ * D) := by ring
  have hPS' : P * (X N / (82 * c₀ * D) * ((A * (1 - 40 / 41) + B) / (1 - 40 / 41) ^ 2)) ≤
      11 / 200 * X N := by
    rw [hSval]; exact hPS
  have hPS'' := (mul_le_mul_of_nonneg_left hS hP0).trans hPS'
  -- assembly
  refine hmain.trans ?_
  rw [show Real.log (8 * (N : ℝ)) * Real.log 4 * (x N * Real.sqrt Real.pi / 2) = x N * P by
      rw [hPdef]; ring, mul_assoc, show 1 / 10 * (x N * X N) = x N * (X N / 10) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hx0.le
  rw [mul_add, mul_add]
  linarith

end TwoPrimesSquare
