module

public import TwoPrimesSquare.CircleMethod.TBound.Weyl

/-!
# The sup bound for `T` off the major arcs, with explicit constants

For `N ≥ 1`, `1 ≤ Q ≤ X = √N`, `r > 0` and `α ∉ 𝔐_{δ₀,r}`,
`‖T(α)‖ ≤ X/(2√r) + E(X, Q)` (`norm_T_le_off_major`), where `E = supErr X Q` is the larger of
* `E_A = πQ(X + Q)/X + 4πQ(X + Q)²/X² + 2π²Q³/X²`, and
* `E_B = (1 + 2π) √(9X + 16X²/Q + (4X + 2X²/Q)(1 + log(X²/Q)))`.

With `Q = X^{7/10}`, `E_A ≈ 5πX^{7/10}` and `E_B ≈ 82 X^{13/20}` at `X = 10^18`.

**Proof.** Take `a/q` with `gcd(a, q) = 1`, `q ≤ n = ⌊X²/Q⌋` and `|qα − a| ≤ 1/(n + 1)`
(`exists_reduced_approx`), and write `α = a/q + β`.
* `q ≤ Q`: `T = (G(a,q)/q) X F(βN) + O(E_A)` (`norm_T_sub_main_le`). As `α ∉ 𝔐_{δ₀,r}`,
  either `q > r` (odd `q`) or `q > 2r` (even `q`), and then `|G|²/q² · |F|² ≤ 1/(4r)` from
  `|G|² ≤ 2q` and `|F| ≤ 1/2`; or `|βN| > 7r/q` (odd) or `> 14r/q` (even), and then
  `|F(βN)| ≤ (7/4)/|βN|` (`norm_Fk_le`) gives the same. This is `norm_main_le`.
* `q > Q`: Weyl's inequality (`norm_T_weyl`), with `Q < q ≤ X²/Q`.

Everything in this file is proved.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TwoPrimesSquare

/-- The arithmetic behind the main-term bound: `4r G² F² ≤ q²`, where `c = 1` (odd `q`) or
`c = 2` (even `q`), `G² ≤ cq`, `F ≤ 1/2`, and, when `q ≤ cr`, `L > 7cr/q` with `FL ≤ 7/4`. -/
theorem main_arith {q r G F L c : ℝ} (hq : 0 < q) (hr : 0 < r) (hc1 : 1 ≤ c)
    (hF0 : 0 ≤ F) (hG : G ^ 2 ≤ c * q) (hF2 : F ≤ 1 / 2) (hFL : 7 / 2 ≤ L → F * L ≤ 7 / 4)
    (hnot : q ≤ c * r → 7 * c * r / q < L) : 4 * r * (G ^ 2 * F ^ 2) ≤ q ^ 2 := by
  have hc : 0 < c := by linarith
  by_cases hqr : q ≤ c * r
  · have hL := hnot hqr
    have h7 : 7 ≤ 7 * c * r / q := by
      rw [le_div_iff₀ hq]
      nlinarith
    have h1 : F * (7 * c * r / q) ≤ 7 / 4 :=
      (mul_le_mul_of_nonneg_left hL.le hF0).trans (hFL (by linarith))
    have h2 : 4 * c * r * F ≤ q := by
      have e : F * (7 * c * r / q) * q = 7 * (c * r * F) := by field_simp
      nlinarith
    have h3 : 16 * c ^ 2 * r ^ 2 * F ^ 2 ≤ q ^ 2 := by
      have := mul_le_mul h2 h2 (by positivity) hq.le
      nlinarith
    have h4 : (4 * c ^ 2 * r) * (4 * r * (G ^ 2 * F ^ 2)) ≤ (4 * c ^ 2 * r) * q ^ 2 := by
      have hcc : c * (c * r) ≤ 4 * c ^ 2 * r := by nlinarith [mul_pos (pow_pos hc 2) hr]
      calc (4 * c ^ 2 * r) * (4 * r * (G ^ 2 * F ^ 2)) = G ^ 2 * (16 * c ^ 2 * r ^ 2 * F ^ 2) := by
            ring
        _ ≤ (c * q) * q ^ 2 := mul_le_mul hG h3 (by positivity) (by positivity)
        _ ≤ (c * (c * r)) * q ^ 2 := by gcongr
        _ ≤ (4 * c ^ 2 * r) * q ^ 2 := mul_le_mul_of_nonneg_right hcc (sq_nonneg q)
    exact le_of_mul_le_mul_left h4 (by positivity)
  · have hqr' : c * r ≤ q := (not_le.mp hqr).le
    have hF2' : F ^ 2 ≤ 1 / 4 := by nlinarith
    calc 4 * r * (G ^ 2 * F ^ 2) ≤ 4 * r * ((c * q) * (1 / 4)) := by gcongr
      _ = (c * r) * q := by ring
      _ ≤ q * q := by gcongr
      _ = q ^ 2 := by ring

/-- **The main term off the major arc around `a/q`.** If `a/q + β` is not on the arc of
`𝔐_{δ₀,r}` around `a/q`, then `‖(G(a,q)/q) X F(βN)‖ ≤ X/(2√r)`. -/
theorem norm_main_le (N : ℕ) (hN : 0 < N) (q : ℕ) (hq : 0 < q) (a : ℤ)
    (hcop : Int.gcd a q = 1) (β : ℝ) {r : ℝ} (hr : 0 < r)
    (hnot : ¬ ((Odd q ∧ (q : ℝ) ≤ r ∧ |β| ≤ δ₀ * r / (2 * q * x N)) ∨
      (Even q ∧ (q : ℝ) ≤ 2 * r ∧ |β| ≤ δ₀ * r / (q * x N)))) :
    ‖Gz a q / q * ((X N : ℂ) * Fk (β * N))‖ ≤ X N / (2 * Real.sqrt r) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hX : 0 < X N := Real.sqrt_pos.mpr hNR
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hxN : x N = 4 * N / 7 := by unfold x nu; ring
  have hδ : δ₀ = 8 := rfl
  have habs : |β * N| = |β| * N := by rw [abs_mul, abs_of_pos hNR]
  -- `|βN|` exceeds `7cr/q` whenever `q ≤ cr`
  have hnot' : (q : ℝ) ≤ (if Odd q then 1 else 2) * r →
      7 * (if Odd q then 1 else 2) * r / q < |β * N| := by
    intro hqr
    rw [habs]
    rcases Nat.even_or_odd q with he | ho
    · have hne : ¬ Odd q := Nat.not_odd_iff_even.mpr he
      rw [ite_eq_right hne] at hqr ⊢
      have hβ : δ₀ * r / (q * x N) < |β| := by
        by_contra h
        exact hnot (Or.inr ⟨he, hqr, not_lt.mp h⟩)
      have e : 7 * 2 * r / q = δ₀ * r / (q * x N) * N := by
        rw [hxN, hδ]; field_simp; ring
      rw [e]
      exact mul_lt_mul_of_pos_right hβ hNR
    · rw [ite_eq_left ho] at hqr ⊢
      have hβ : δ₀ * r / (2 * q * x N) < |β| := by
        by_contra h
        exact hnot (Or.inl ⟨ho, by linarith, not_lt.mp h⟩)
      have e : 7 * 1 * r / q = δ₀ * r / (2 * q * x N) * N := by
        rw [hxN, hδ]; field_simp; ring
      rw [e]
      exact mul_lt_mul_of_pos_right hβ hNR
  have hc1 : (1 : ℝ) ≤ (if Odd q then 1 else 2) := by split_ifs <;> norm_num
  have hFL : 7 / 2 ≤ |β * N| → ‖Fk (β * N)‖ * |β * N| ≤ 7 / 4 := fun h =>
    (le_div_iff₀ (by linarith)).mp (norm_Fk_le h)
  have hkey := main_arith hqR hr hc1 (norm_nonneg (Fk (β * N)))
    (normSq_Gz_le a q hq hcop) (norm_Fk_le_half _) hFL hnot'
  -- from `4r G² F² ≤ q²` to `2√r G F ≤ q`
  have hy0 : 0 ≤ 2 * Real.sqrt r * (‖Gz a q‖ * ‖Fk (β * N)‖) := by positivity
  have hy : 2 * Real.sqrt r * (‖Gz a q‖ * ‖Fk (β * N)‖) ≤ q := by
    have h1 : (2 * Real.sqrt r * (‖Gz a q‖ * ‖Fk (β * N)‖)) ^ 2 =
        4 * r * (‖Gz a q‖ ^ 2 * ‖Fk (β * N)‖ ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hr.le]; ring
    calc 2 * Real.sqrt r * (‖Gz a q‖ * ‖Fk (β * N)‖)
        = Real.sqrt ((2 * Real.sqrt r * (‖Gz a q‖ * ‖Fk (β * N)‖)) ^ 2) :=
          (Real.sqrt_sq hy0).symm
      _ ≤ Real.sqrt ((q : ℝ) ^ 2) := Real.sqrt_le_sqrt (by rw [h1]; exact hkey)
      _ = q := Real.sqrt_sq hqR.le
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hX]
  have hGF : ‖Gz a q‖ * ‖Fk (β * N)‖ / q ≤ 1 / (2 * Real.sqrt r) := by
    rw [div_le_div_iff₀ hqR (by positivity)]
    linarith
  calc ‖Gz a q‖ / q * (X N * ‖Fk (β * N)‖) = X N * (‖Gz a q‖ * ‖Fk (β * N)‖ / q) := by ring
    _ ≤ X N * (1 / (2 * Real.sqrt r)) := mul_le_mul_of_nonneg_left hGF hX.le
    _ = X N / (2 * Real.sqrt r) := by ring

/-- The error term in the sup bound for `T`: the larger of the residue-class error for
`q ≤ Q` and Weyl's bound for `Q < q ≤ X²/Q`. -/
noncomputable def supErr (Xr Q : ℝ) : ℝ :=
  max (Q * (Xr + Q) * Real.pi / Xr + 4 * Real.pi * Q * (Xr + Q) ^ 2 / Xr ^ 2 +
      2 * Real.pi ^ 2 * Q ^ 3 / Xr ^ 2)
    ((1 + 2 * Real.pi) * Real.sqrt (9 * Xr + 16 * Xr ^ 2 / Q +
      (4 * Xr + 2 * (Xr ^ 2 / Q)) * (1 + Real.log (Xr ^ 2 / Q))))

theorem supErr_nonneg {Xr Q : ℝ} : 0 ≤ supErr Xr Q :=
  le_max_of_le_right (by positivity)

theorem one_le_X {N : ℕ} (hN : 0 < N) : 1 ≤ X N := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold X
  rw [Real.le_sqrt zero_le_one (by positivity), one_pow]
  exact hNR

/-- **The sup bound for `T` off the major arcs.** For `N ≥ 1`, `1 ≤ Q ≤ X`, `r > 0` and
`α ∉ 𝔐_{δ₀,r}`, `‖T(α)‖ ≤ X/(2√r) + supErr X Q`. -/
theorem norm_T_le_off_major (N : ℕ) (hN : 0 < N) {Q : ℝ} (hQ1 : 1 ≤ Q) (hQX : Q ≤ X N)
    {r : ℝ} (hr : 0 < r) {α : ℝ} (hα : α ∉ majorArcs δ₀ r (x N)) :
    ‖T N α‖ ≤ X N / (2 * Real.sqrt r) + supErr (X N) Q := by
  have hX1 := one_le_X hN
  have hX : 0 < X N := by linarith
  have hQ : 0 < Q := by linarith
  have hmain0 : 0 ≤ X N / (2 * Real.sqrt r) := by positivity
  -- Dirichlet approximation at level `n = ⌊X²/Q⌋`
  have hXQ : X N ≤ X N ^ 2 / Q := by
    rw [le_div_iff₀ hQ]; nlinarith
  have hn_le : ((⌊X N ^ 2 / Q⌋₊ : ℕ) : ℝ) ≤ X N ^ 2 / Q := Nat.floor_le (by positivity)
  have hn_lt : X N ^ 2 / Q < ((⌊X N ^ 2 / Q⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hn1 : 0 < ⌊X N ^ 2 / Q⌋₊ := Nat.floor_pos.mpr (by linarith)
  generalize ⌊X N ^ 2 / Q⌋₊ = n at hn_le hn_lt hn1
  obtain ⟨q, a, hq, hqn, hcop, happ⟩ := exists_reduced_approx α hn1
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqnR : (q : ℝ) ≤ n := by exact_mod_cast hqn
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = α - a / q := ⟨_, rfl⟩
  have hαβ : α = a / q + β := by rw [hβ]; ring
  have hβq : |β| * q ≤ 1 / ((n : ℝ) + 1) := by
    calc |β| * q = |(q : ℝ) * α - a| := by
          rw [← abs_of_pos hqR, ← abs_mul, abs_of_pos hqR, hβ]
          congr 1
          field_simp
      _ ≤ 1 / ((n : ℝ) + 1) := happ
  by_cases hqQ : (q : ℝ) ≤ Q
  · -- `q ≤ Q`: residue classes
    have hqM : q ≤ Nat.sqrt N := by
      have h1 := X_lt_sqrt_add_one N
      have h2 : (q : ℝ) < (Nat.sqrt N : ℝ) + 1 := by linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast h2)
    have happrox := norm_T_sub_main_le N hN q hq hqM a β
    rw [← hαβ] at happrox
    have hnot : ¬ ((Odd q ∧ (q : ℝ) ≤ r ∧ |β| ≤ δ₀ * r / (2 * q * x N)) ∨
        (Even q ∧ (q : ℝ) ≤ 2 * r ∧ |β| ≤ δ₀ * r / (q * x N))) := by
      intro h
      exact hα ⟨q, a, hq, hcop, by rw [← hβ]; exact h⟩
    have hM := norm_main_le N hN q hq a hcop β hr hnot
    have hqb : |β| * q ≤ Q / X N ^ 2 := by
      refine hβq.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have := (div_lt_iff₀ hQ).mp hn_lt
      linarith
    have hE : (q : ℝ) * ((X N + q) * (Real.pi / X N + 4 * Real.pi * |β| * (X N + q)) +
        2 * Real.pi ^ 2 * q ^ 2 / X N ^ 2) ≤ supErr (X N) Q := by
      refine le_trans ?_ (le_max_left _ _)
      calc (q : ℝ) * ((X N + q) * (Real.pi / X N + 4 * Real.pi * |β| * (X N + q)) +
            2 * Real.pi ^ 2 * q ^ 2 / X N ^ 2)
          = q * (X N + q) * Real.pi / X N + 4 * Real.pi * (|β| * q) * (X N + q) ^ 2 +
              2 * Real.pi ^ 2 * q ^ 3 / X N ^ 2 := by ring
        _ ≤ Q * (X N + Q) * Real.pi / X N + 4 * Real.pi * (Q / X N ^ 2) * (X N + Q) ^ 2 +
              2 * Real.pi ^ 2 * Q ^ 3 / X N ^ 2 := by gcongr
        _ = Q * (X N + Q) * Real.pi / X N + 4 * Real.pi * Q * (X N + Q) ^ 2 / X N ^ 2 +
              2 * Real.pi ^ 2 * Q ^ 3 / X N ^ 2 := by ring
    set M : ℂ := Gz a q / q * ((X N : ℂ) * Fk (β * N))
    calc ‖T N α‖ = ‖M + (T N α - M)‖ := by rw [add_sub_cancel]
      _ ≤ ‖M‖ + ‖T N α - M‖ := norm_add_le _ _
      _ ≤ X N / (2 * Real.sqrt r) + supErr (X N) Q := add_le_add hM (happrox.trans hE)
  · -- `q > Q`: Weyl's inequality
    have hQq : Q < q := not_le.mp hqQ
    have hα2 : |α - a / q| ≤ 1 / (q : ℝ) ^ 2 := by
      rw [← hβ]
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / q := one_div_le_one_div_of_le hqR (by linarith)
      rw [show 1 / (q : ℝ) ^ 2 = 1 / q / q by ring, le_div_iff₀ hqR]
      linarith
    have hW := norm_T_weyl N hN α q hq a hcop hα2
    have hqX2 : (q : ℝ) ≤ X N ^ 2 / Q := hqnR.trans hn_le
    have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
    have hlog : Real.log q ≤ Real.log (X N ^ 2 / Q) := Real.log_le_log hqR hqX2
    have hexp : X N + 2 * (2 * X N / q + 1) * (4 * X N + q * (1 + Real.log q)) =
        9 * X N + 16 * X N ^ 2 / q + (4 * X N + 2 * q) * (1 + Real.log q) := by
      field_simp
      ring
    have hin : X N + 2 * (2 * X N / q + 1) * (4 * X N + q * (1 + Real.log q)) ≤
        9 * X N + 16 * X N ^ 2 / Q +
          (4 * X N + 2 * (X N ^ 2 / Q)) * (1 + Real.log (X N ^ 2 / Q)) := by
      rw [hexp]
      have h1 : 16 * X N ^ 2 / q ≤ 16 * X N ^ 2 / Q :=
        div_le_div_of_nonneg_left (by positivity) hQ hQq.le
      have h2 : (4 * X N + 2 * q) * (1 + Real.log q) ≤
          (4 * X N + 2 * (X N ^ 2 / Q)) * (1 + Real.log (X N ^ 2 / Q)) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      linarith
    have hB : ‖T N α‖ ≤ supErr (X N) Q := by
      refine hW.trans (le_trans ?_ (le_max_right _ _))
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hin) (by positivity)
    linarith

/-- The sup bound in the form taken by `norm_Imin_le_of_sup_bound`. -/
theorem sup_bound_shells (N : ℕ) (hN : 0 < N) {Q : ℝ} (hQ1 : 1 ≤ Q) (hQX : Q ≤ X N)
    (K : ℕ) (r : ℕ → ℝ) (hr : ∀ k, 0 < r k) :
    ∀ k ≤ K, ∀ α ∈ Set.Ioc (0 : ℝ) 1 \ majorArcs δ₀ (r k) (x N),
      ‖T N α‖ ≤ X N / (2 * Real.sqrt (r k)) + supErr (X N) Q :=
  fun k _ _ hα => norm_T_le_off_major N hN hQ1 hQX (hr k) hα.2

end TwoPrimesSquare
