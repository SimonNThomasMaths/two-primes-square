module

public import TwoPrimesSquare.CircleMethod.Setup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The singular integral and its lower bound `j(7/4) ≥ 1/4`

The singular integral of `N = p₁ + p₂ + m²` with our weights is `J(N) = x X j(ν)`, where
`k(t) = ∫_0^t η(u) η(t - u) du` and `j(ν) = ∫_0^1 ψ(σ) k(ν(1 - σ²)) dσ`. Numerically
`j(7/4) = 0.34887…`. We prove `j(7/4) ≥ 1/4` with elementary bounds:

* `η(u) η(t - u) = e^{-t²/4} e^{-(u - t/2)²} ≥ e^{-t²/4} (1 - (u - t/2)²)`, so
  `k(t) ≥ e^{-t²/4} (t - t³/12)`;
* `e^{-y} ≥ (1 - y/4)⁴` for `0 ≤ y ≤ 4`;
* `sin(πσ) = cos(π(σ - 1/2)) ≥ 1 - π² (σ - 1/2)²/2`, with `π < 3.1416`;
* the range `[0, 1]` is cut into 16 equal pieces, on each of which both factors are bounded
  below by constants. The resulting rational sum is `0.2619… ≥ 1/4`.

Everything in this file is proved.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TwoPrimesSquare

open MeasureTheory

/-- `k(t) = ∫_0^t η(u) η(t - u) du`. -/
noncomputable def kfun (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, η u * η (t - u)

/-- `j(ν) = ∫_0^1 ψ(σ) k(ν(1 - σ²)) dσ`; the singular integral is `J(N) = x X j(ν)`. -/
noncomputable def jnu : ℝ := ∫ σ in (0 : ℝ)..1, ψ σ * kfun (nu * (1 - σ ^ 2))

theorem continuous_η : Continuous η := by unfold η; fun_prop

theorem continuous_ψ : Continuous ψ := by unfold ψ; fun_prop

theorem continuous_kfun : Continuous kfun := by
  unfold kfun
  have h : Continuous (Function.uncurry fun (t u : ℝ) => η u * η (t - u)) := by
    unfold Function.uncurry η
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous h continuous_id

theorem kfun_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ kfun t := by
  unfold kfun
  exact intervalIntegral.integral_nonneg (μ := volume) ht fun u _ =>
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

/-- `∫_0^t (1 - (u - t/2)²) du = t - t³/12`. -/
theorem integral_one_sub_sq (t : ℝ) :
    ∫ u in (0 : ℝ)..t, (1 - (u - t / 2) ^ 2) = t - t ^ 3 / 12 := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ => u - (u - t / 2) ^ 3 / 3) (1 - (u - t / 2) ^ 2) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ => (u - t / 2) ^ 3) (3 * (u - t / 2) ^ 2) u := by
      simpa using ((hasDerivAt_id' u).sub_const (t / 2)).fun_pow 3
    convert (hasDerivAt_id' u).sub (h1.div_const 3) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- `k(t) ≥ e^{-t²/4} (t - t³/12)` for `t ≥ 0`. -/
theorem kfun_lower {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t ^ 2 / 4) * (t - t ^ 3 / 12) ≤ kfun t := by
  have hpt : ∀ u : ℝ, Real.exp (-t ^ 2 / 4) * (1 - (u - t / 2) ^ 2) ≤ η u * η (t - u) := by
    intro u
    unfold η
    rw [← Real.exp_add]
    have hsplit : -u ^ 2 / 2 + -(t - u) ^ 2 / 2 = -t ^ 2 / 4 + -(u - t / 2) ^ 2 := by ring
    rw [hsplit, Real.exp_add]
    have h1 : 1 - (u - t / 2) ^ 2 ≤ Real.exp (-(u - t / 2) ^ 2) := by
      linarith [Real.add_one_le_exp (-(u - t / 2) ^ 2)]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  calc Real.exp (-t ^ 2 / 4) * (t - t ^ 3 / 12)
      = ∫ u in (0 : ℝ)..t, Real.exp (-t ^ 2 / 4) * (1 - (u - t / 2) ^ 2) := by
        rw [intervalIntegral.integral_const_mul, integral_one_sub_sq]
    _ ≤ kfun t := by
        unfold kfun
        refine intervalIntegral.integral_mono_on (μ := volume) ht
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by unfold η; fun_prop) _ _) fun u _ => hpt u

/-- `e^{-y} ≥ (1 - y/4)⁴` for `0 ≤ y ≤ 4`. -/
theorem exp_neg_ge {y : ℝ} (hy : y ≤ 4) : (1 - y / 4) ^ 4 ≤ Real.exp (-y) := by
  have h1 : 1 - y / 4 ≤ Real.exp (-y / 4) := by linarith [Real.add_one_le_exp (-y / 4)]
  have h0 : 0 ≤ 1 - y / 4 := by linarith
  calc (1 - y / 4) ^ 4 ≤ Real.exp (-y / 4) ^ 4 := pow_le_pow_left₀ h0 h1 4
    _ = Real.exp (-y) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring

/-- `sin(πσ) ≥ 1 - π²(σ - 1/2)²/2`. -/
theorem sin_pi_ge (σ : ℝ) : 1 - Real.pi ^ 2 * (σ - 1 / 2) ^ 2 / 2 ≤ Real.sin (Real.pi * σ) := by
  rw [← Real.cos_sub_pi_div_two]
  have := Real.one_sub_sq_div_two_le_cos (x := Real.pi * σ - Real.pi / 2)
  have hsq : (Real.pi * σ - Real.pi / 2) ^ 2 = Real.pi ^ 2 * (σ - 1 / 2) ^ 2 := by ring
  linarith

/-! ### The 16 pieces -/

/-- Distance from `1/2` to the far end of the `i`-th piece `[i/16, (i+1)/16]`. -/
noncomputable def far (i : ℕ) : ℝ := if i < 8 then 1 / 2 - i / 16 else (i + 1) / 16 - 1 / 2

/-- Lower bound for `sin(πσ)` on the `i`-th piece. -/
noncomputable def cc (i : ℕ) : ℝ := 1 - (31416 / 10000) ^ 2 * far i ^ 2 / 2

/-- `t = ν(1 - σ²)` at the right end of the `i`-th piece (its smallest value there). -/
noncomputable def tlo (i : ℕ) : ℝ := 7 / 4 * (1 - ((i + 1) / 16) ^ 2)

/-- `t = ν(1 - σ²)` at the left end of the `i`-th piece (its largest value there). -/
noncomputable def thi (i : ℕ) : ℝ := 7 / 4 * (1 - (i / 16) ^ 2)

/-- Lower bound for `k(t)` on the `i`-th piece. -/
noncomputable def KK (i : ℕ) : ℝ := (1 - thi i ^ 2 / 16) ^ 4 * (tlo i - tlo i ^ 3 / 12)

/-- Lower bound for the integrand on the `i`-th piece. -/
noncomputable def Lpiece (i : ℕ) : ℝ := if i = 0 ∨ i = 15 then 0 else cc i ^ 2 * KK i

theorem sq_sub_half_le_far {i : ℕ} (hi : i < 16) {σ : ℝ}
    (hσ : σ ∈ Set.Icc ((i : ℝ) / 16) ((i + 1) / 16)) : (σ - 1 / 2) ^ 2 ≤ far i ^ 2 := by
  obtain ⟨h1, h2⟩ := hσ
  unfold far
  split_ifs with h
  · have hi' : (i : ℝ) ≤ 7 := by exact_mod_cast (by omega : i ≤ 7)
    have ha : 0 ≤ 1 / 2 - σ := by linarith
    nlinarith
  · have hi' : (8 : ℝ) ≤ i := by exact_mod_cast (by omega : 8 ≤ i)
    have ha : 0 ≤ σ - 1 / 2 := by linarith
    nlinarith

theorem piece_bound {i : ℕ} (hi : i < 16) {σ : ℝ}
    (hσ : σ ∈ Set.Icc ((i : ℝ) / 16) ((i + 1) / 16)) :
    Lpiece i ≤ ψ σ * kfun (nu * (1 - σ ^ 2)) := by
  have hσ0 : 0 ≤ σ := le_trans (by positivity) hσ.1
  have hσ1 : σ ≤ 1 := le_trans hσ.2 (by
    have : (i : ℝ) + 1 ≤ 16 := by exact_mod_cast (by omega : i + 1 ≤ 16)
    linarith)
  have ht0 : 0 ≤ nu * (1 - σ ^ 2) := by
    unfold nu
    have : σ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hψ0 : 0 ≤ ψ σ := by unfold ψ; positivity
  unfold Lpiece
  split_ifs with h0
  · exact mul_nonneg hψ0 (kfun_nonneg ht0)
  have hi0 : i ≠ 0 := fun h => h0 (Or.inl h)
  have hi15 : i ≠ 15 := fun h => h0 (Or.inr h)
  -- the numerical facts about the piece
  have hcc : 0 ≤ cc i := by
    unfold cc far
    interval_cases i <;> first | exact absurd rfl hi0 | exact absurd rfl hi15 | norm_num
  have hthi : 0 ≤ 1 - thi i ^ 2 / 16 := by
    unfold thi
    interval_cases i <;> first | exact absurd rfl hi0 | exact absurd rfl hi15 | norm_num
  have htlo : 0 ≤ tlo i := by
    unfold tlo
    interval_cases i <;> first | exact absurd rfl hi0 | exact absurd rfl hi15 | norm_num
  have hthi2 : thi i ≤ 2 := by
    unfold thi
    interval_cases i <;> first | exact absurd rfl hi0 | exact absurd rfl hi15 | norm_num
  have htlo3 : 0 ≤ tlo i - tlo i ^ 3 / 12 := by
    unfold tlo
    interval_cases i <;> first | exact absurd rfl hi0 | exact absurd rfl hi15 | norm_num
  -- `ψ(σ) ≥ cc i²`
  have hψ : cc i ^ 2 ≤ ψ σ := by
    have hfar := sq_sub_half_le_far hi hσ
    have hpi : Real.pi ^ 2 ≤ (31416 / 10000) ^ 2 := by
      have := Real.pi_lt_d4
      have := Real.pi_pos
      nlinarith
    have hsin : cc i ≤ Real.sin (Real.pi * σ) := by
      have := sin_pi_ge σ
      unfold cc
      have : Real.pi ^ 2 * (σ - 1 / 2) ^ 2 ≤ (31416 / 10000) ^ 2 * far i ^ 2 :=
        mul_le_mul hpi hfar (sq_nonneg _) (by positivity)
      linarith
    unfold ψ
    exact pow_le_pow_left₀ hcc hsin 2
  -- `k(t) ≥ KK i`
  have hk : KK i ≤ kfun (nu * (1 - σ ^ 2)) := by
    set t := nu * (1 - σ ^ 2) with ht_def
    have htle : t ≤ thi i := by
      unfold thi
      rw [ht_def]
      unfold nu
      have : ((i : ℝ) / 16) ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ (by positivity) hσ.1 2
      nlinarith
    have htge : tlo i ≤ t := by
      unfold tlo
      rw [ht_def]
      unfold nu
      have : σ ^ 2 ≤ (((i : ℝ) + 1) / 16) ^ 2 := pow_le_pow_left₀ hσ0 hσ.2 2
      nlinarith
    have hexp : (1 - thi i ^ 2 / 16) ^ 4 ≤ Real.exp (-t ^ 2 / 4) := by
      have h1 : (1 - thi i ^ 2 / 16) ^ 4 = (1 - thi i ^ 2 / 4 / 4) ^ 4 := by ring
      have h2 : thi i ^ 2 / 4 ≤ 4 := by nlinarith
      calc (1 - thi i ^ 2 / 16) ^ 4 ≤ Real.exp (-(thi i ^ 2 / 4)) := by
            rw [h1]; exact exp_neg_ge h2
        _ ≤ Real.exp (-t ^ 2 / 4) := by
            apply Real.exp_le_exp.mpr
            have : t ^ 2 ≤ thi i ^ 2 := pow_le_pow_left₀ ht0 htle 2
            linarith
    have hpoly : tlo i - tlo i ^ 3 / 12 ≤ t - t ^ 3 / 12 := by
      have : t ^ 2 + t * tlo i + tlo i ^ 2 ≤ 12 := by nlinarith
      nlinarith
    calc KK i = (1 - thi i ^ 2 / 16) ^ 4 * (tlo i - tlo i ^ 3 / 12) := rfl
      _ ≤ Real.exp (-t ^ 2 / 4) * (t - t ^ 3 / 12) :=
          mul_le_mul hexp hpoly htlo3 (Real.exp_pos _).le
      _ ≤ kfun t := kfun_lower ht0
  have hKK : 0 ≤ KK i := mul_nonneg (pow_nonneg hthi 4) htlo3
  exact mul_le_mul hψ hk hKK hψ0

/-- A step-function lower bound for an integral over `[0, 1]` with `n` equal pieces. -/
theorem integral_ge_of_pieces {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) (hn : 0 < n)
    (L : ℕ → ℝ) (hL : ∀ i < n, ∀ σ ∈ Set.Icc ((i : ℝ) / n) ((i + 1) / n), L i ≤ f σ) :
    ∑ i ∈ Finset.range n, L i / n ≤ ∫ σ in (0 : ℝ)..1, f σ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
    (a := fun k : ℕ => (k : ℝ) / n) (n := n)
    (fun k _ => hf.intervalIntegrable _ _)
  simp only [Nat.cast_zero, zero_div] at hsum
  rw [div_self hn'.ne'] at hsum
  rw [← hsum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hle : (i : ℝ) / n ≤ ((i + 1 : ℕ) : ℝ) / n := by
    gcongr
    exact_mod_cast Nat.le_succ i
  calc L i / n = ∫ _ in (i : ℝ) / n..((i + 1 : ℕ) : ℝ) / n, L i := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        push_cast
        field_simp
        ring
    _ ≤ ∫ σ in (i : ℝ) / n..((i + 1 : ℕ) : ℝ) / n, f σ := by
        refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
          (hf.intervalIntegrable _ _) fun σ hσ => hL i hi' σ ?_
        push_cast at hσ
        exact hσ

/-- **`j(7/4) ≥ 1/4`**. -/
theorem one_fourth_le_jnu : 1 / 4 ≤ jnu := by
  have hcont : Continuous fun σ : ℝ => ψ σ * kfun (nu * (1 - σ ^ 2)) :=
    continuous_ψ.mul (continuous_kfun.comp (by fun_prop))
  have hmain := integral_ge_of_pieces hcont 16 (by norm_num) Lpiece fun i hi σ hσ => by
    push_cast at hσ
    exact piece_bound hi hσ
  have hval : (1 : ℝ) / 4 ≤ ∑ i ∈ Finset.range 16, Lpiece i / (16 : ℕ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Lpiece, cc, far, KK, tlo, thi]
    norm_num
  unfold jnu
  linarith

end TwoPrimesSquare
