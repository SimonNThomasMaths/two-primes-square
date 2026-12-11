module

public import TwoPrimesSquare.CircleMethod.MajorArc.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The one-sided Gaussian and `S₀`

`η₊(t) = e^{-t²/2}` for `t > 0` and `0` otherwise. Its Fourier transform gives
`S₀(β) = x 𝓕η₊(-βx)` (`S0_eq`), and

* `‖𝓕η₊(ξ)‖ ≤ √(2π)/2 ≤ 1.26` (`norm_fourier_etaP_le`), so `‖S₀‖ ≤ 2x` (`norm_S0_le`);
* `‖𝓕η₊(ξ)‖ ≤ 1/(π|ξ|)` by integration by parts on `(0, ∞)` (`norm_I_le`).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TwoPrimesSquare

open MeasureTheory Filter Topology
open scoped FourierTransform

theorem fourierChar_eq_e (t : ℝ) : ((Real.fourierChar t : Circle) : ℂ) = e t := by
  rw [Real.fourierChar_apply]
  unfold e
  congr 1
  push_cast
  ring

/-- The one-sided Gaussian `η₊`. -/
noncomputable def etaP : ℝ → ℂ :=
  (Set.Ioi (0 : ℝ)).indicator (fun t => (Real.exp (-t ^ 2 / 2) : ℂ))

theorem integrable_gauss : Integrable (fun t : ℝ => Real.exp (-t ^ 2 / 2)) := by
  have h := integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
  convert h using 2 with t
  ring_nf

theorem integrable_etaP : Integrable etaP := by
  unfold etaP
  exact (integrable_gauss.ofReal).indicator measurableSet_Ioi

/-- `∫_0^∞ η(t) e(ct) dt = 𝓕η₊(-c)`. -/
theorem integral_Ioi_eq_fourier (c : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t ^ 2 / 2) : ℂ) * e (c * t) = 𝓕 etaP (-c) := by
  rw [Real.fourier_real_eq, ← integral_indicator measurableSet_Ioi]
  congr 1
  ext t
  unfold etaP
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Circle.smul_def, fourierChar_eq_e,
      smul_eq_mul, mul_comm]
    congr 2
    ring
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]

theorem S0_eq (N : ℕ) (β : ℝ) : S0 N β = (x N : ℂ) * 𝓕 etaP (-(β * x N)) := by
  unfold S0
  rw [← integral_Ioi_eq_fourier]

theorem integral_gauss_Ioi : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2) ≤ 126 / 100 := by
  have h := integral_gaussian_Ioi (1 / 2)
  have h' : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2) = √(Real.pi / (1 / 2)) / 2 := by
    rw [← h]
    congr 1
    ext t
    ring_nf
  rw [h']
  have hpi := pi_lt'
  have hs : √(Real.pi / (1 / 2)) ≤ 252 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith
  linarith

theorem norm_fourier_etaP_le (ξ : ℝ) : ‖𝓕 etaP ξ‖ ≤ 126 / 100 := by
  refine (Real.norm_fourier_le_integral_norm etaP ξ).trans (le_trans (le_of_eq ?_)
    integral_gauss_Ioi)
  rw [← integral_indicator measurableSet_Ioi]
  congr 1
  ext t
  unfold etaP
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, norm_zero]

theorem norm_S0_le {N : ℕ} (hN : 0 < N) (β : ℝ) : ‖S0 N β‖ ≤ 2 * x N := by
  have hx := x_pos hN
  rw [S0_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  have := norm_fourier_etaP_le (-(β * x N))
  nlinarith

theorem continuous_fourier_etaP : Continuous (𝓕 etaP) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by fun_prop) integrable_etaP

theorem continuous_S0 (N : ℕ) : Continuous (S0 N) := by
  have h : S0 N = fun β => (x N : ℂ) * 𝓕 etaP (-(β * x N)) := by
    ext β; exact S0_eq N β
  rw [h]
  exact continuous_const.mul (continuous_fourier_etaP.comp (by fun_prop))

/-- `∫_0^∞ t e^{-t²/2} dt = 1`. -/
theorem integral_mul_gauss : ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-t ^ 2 / 2) = 1 := by
  have h := integral_mul_cexp_neg_mul_sq (b := (1 / 2 : ℂ)) (by norm_num)
  have h1 : (∫ t in Set.Ioi (0 : ℝ), ((t * Real.exp (-t ^ 2 / 2) : ℝ) : ℂ)) =
      ∫ r in Set.Ioi (0 : ℝ), (r : ℂ) * Complex.exp (-(1 / 2) * (r : ℂ) ^ 2) := by
    congr 1
    ext t
    push_cast
    congr 2
    ring
  have h2 : (∫ t in Set.Ioi (0 : ℝ), ((t * Real.exp (-t ^ 2 / 2) : ℝ) : ℂ)) = 1 := by
    rw [h1, h]
    norm_num
  rw [integral_complex_ofReal] at h2
  exact_mod_cast h2

/-- **Integration by parts:** `|∫_0^∞ η(t) e(ct) dt| ≤ 1/(π|c|)`. -/
theorem norm_I_le {c : ℝ} (hc : c ≠ 0) :
    ‖∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t ^ 2 / 2) : ℂ) * e (c * t)‖ ≤
      1 / (Real.pi * |c|) := by
  have hpi := Real.pi_pos
  have hK0 : (2 * Real.pi * Complex.I * c : ℂ) ≠ 0 := by
    simp [hc, Real.pi_ne_zero, Complex.I_ne_zero]
  have hKn : ‖(2 * Real.pi * Complex.I * c : ℂ)‖ = 2 * Real.pi * |c| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpi]
    norm_num
  have hKpos : 0 < 2 * Real.pi * |c| := by positivity
  set u : ℝ → ℂ := fun t => (Real.exp (-t ^ 2 / 2) : ℂ) with hu_def
  set u' : ℝ → ℂ := fun t => ((-t * Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) with hu'_def
  set v : ℝ → ℂ := fun t => e (c * t) / (2 * Real.pi * Complex.I * c) with hv_def
  set v' : ℝ → ℂ := fun t => e (c * t) with hv'_def
  have hu : ∀ t, HasDerivAt u (u' t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-t) t := by
      have := ((hasDerivAt_pow 2 t).neg).div_const 2
      convert this using 1
      push_cast
      ring
    have h2 := (h1.exp).ofReal_comp
    convert h2 using 1
    rw [hu'_def]
    push_cast
    ring
  have hv : ∀ t, HasDerivAt v (v' t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => c * t) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have h3 := (hasDerivAt_e_comp h1).div_const (2 * Real.pi * Complex.I * c)
    convert h3 using 1
    rw [hv'_def]
    field_simp
  have hcu : Continuous u := by rw [hu_def]; fun_prop
  have hcv : Continuous v := by rw [hv_def]; exact (continuous_e.comp (by fun_prop)).div_const _
  have hcu' : Continuous u' := by rw [hu'_def]; fun_prop
  have hcv' : Continuous v' := by rw [hv'_def]; exact continuous_e.comp (by fun_prop)
  have hnv : ∀ t, ‖v t‖ = 1 / (2 * Real.pi * |c|) := by
    intro t
    rw [hv_def]
    simp only
    rw [norm_div, norm_e, hKn]
  have huv' : IntegrableOn (u * v') (Set.Ioi 0) := by
    refine (integrable_gauss.mono' ((hcu.mul hcv').aestronglyMeasurable) ?_).integrableOn
    refine ae_of_all _ fun t => ?_
    simp only [Pi.mul_apply, hu_def, hv'_def, norm_mul, norm_e, mul_one, Complex.norm_real,
      Real.norm_eq_abs, Real.abs_exp, le_refl]
  have hu'v : IntegrableOn (u' * v) (Set.Ioi 0) := by
    have hg : Integrable (fun t : ℝ => |t * Real.exp (-(1 / 2) * t ^ 2)| / (2 * Real.pi * |c|)) :=
      ((integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).abs).div_const _
    refine (hg.mono' ((hcu'.mul hcv).aestronglyMeasurable) ?_).integrableOn
    refine ae_of_all _ fun t => le_of_eq ?_
    rw [Pi.mul_apply, norm_mul, hnv, hu'_def]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    rw [show -(1 / 2) * t ^ 2 = -t ^ 2 / 2 by ring, abs_mul, abs_mul, abs_neg]
    ring
  have h_zero : Tendsto (u * v) (𝓝[>] 0) (𝓝 (u 0 * v 0)) :=
    ((hcu.mul hcv).tendsto 0).mono_left nhdsWithin_le_nhds
  have h_infty : Tendsto (u * v) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
    have h2 : Tendsto (fun t : ℝ => -t ^ 2 / 2) atTop atBot := by
      have := tendsto_neg_atTop_atBot.comp h1
      convert this using 1
      ext t
      simp [neg_div]
    have h3 : Tendsto (fun t : ℝ => Real.exp (-t ^ 2 / 2) / (2 * Real.pi * |c|)) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp h2).div_const (2 * Real.pi * |c|)
      simpa using this
    refine squeeze_zero_norm (fun t => le_of_eq ?_) h3
    rw [Pi.mul_apply, norm_mul, hnv, hu_def]
    simp only [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    ring
  have hIBP := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (fun t _ => hu t) (fun t _ => hv t)
    huv' hu'v h_zero h_infty
  have hlhs : ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t ^ 2 / 2) : ℂ) * e (c * t) =
      ∫ t in Set.Ioi (0 : ℝ), u t * v' t := rfl
  rw [hlhs, hIBP, zero_sub]
  have hu0v0 : ‖u 0 * v 0‖ = 1 / (2 * Real.pi * |c|) := by
    rw [norm_mul, hnv, hu_def]
    simp
  have hint : ‖∫ t in Set.Ioi (0 : ℝ), u' t * v t‖ ≤ 1 / (2 * Real.pi * |c|) := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    have : ∫ t in Set.Ioi (0 : ℝ), ‖u' t * v t‖ =
        ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-t ^ 2 / 2) * (1 / (2 * Real.pi * |c|)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [norm_mul, hnv, hu'_def]
      simp only [Complex.norm_real, Real.norm_eq_abs]
      rw [abs_mul, abs_neg, abs_of_pos (Set.mem_Ioi.mp ht), Real.abs_exp]
    rw [this, integral_mul_const, integral_mul_gauss, one_mul]
  calc ‖-(u 0 * v 0) - ∫ t in Set.Ioi (0 : ℝ), u' t * v t‖
      ≤ ‖u 0 * v 0‖ + ‖∫ t in Set.Ioi (0 : ℝ), u' t * v t‖ := by
        rw [sub_eq_add_neg]
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, norm_neg]
    _ ≤ 1 / (2 * Real.pi * |c|) + 1 / (2 * Real.pi * |c|) := by rw [hu0v0]; linarith
    _ = 1 / (Real.pi * |c|) := by field_simp; ring

theorem norm_fourier_etaP_le_inv {ξ : ℝ} (hξ : ξ ≠ 0) : ‖𝓕 etaP ξ‖ ≤ 1 / (Real.pi * |ξ|) := by
  have h := norm_I_le (c := -ξ) (neg_ne_zero.mpr hξ)
  rw [integral_Ioi_eq_fourier, neg_neg, abs_neg] at h
  exact h

end TwoPrimesSquare
