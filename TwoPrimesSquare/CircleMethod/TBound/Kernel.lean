module

public import TwoPrimesSquare.CircleMethod.TBound.Arith
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The kernel `F(λ) = ∫_0^1 ψ(s) e(λs²) ds`

* `norm_Fk_le_half`: `‖F(λ)‖ ≤ ∫_0^1 ψ = 1/2`.
* `norm_Fk_le`: `‖F(λ)‖ ≤ (7/4)/|λ|` for `|λ| ≥ 7/2`.

**Decay.** With `δ = 1/λ²`, split `[0, 1] = [0, δ] ∪ [δ, 1]`. On `[δ, 1]` write
`ψ(s) e(λs²) = h(s) · s e(λs²)` with `h(s) = sin²(πs)/s`, and integrate by parts against
`e(λs²)/(4πiλ)`. The boundary terms are `h(1) = 0` and `|h(δ)| ≤ π²δ`. For the derivative,
`|h'| ≤ 2π²` on `(0, 1/2]` and `|h'| ≤ 2π + 4` on `[1/2, 1]`. Altogether
`‖F(λ)‖ ≤ δ + π²δ/(4π|λ|) + (π² + π + 2)/(4π|λ|) ≤ 1.545/|λ|`.

Everything in this file is proved.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TwoPrimesSquare

open MeasureTheory

/-- The kernel `F(λ) = ∫_0^1 ψ(s) e(λs²) ds`. -/
noncomputable def Fk (l : ℝ) : ℂ := ∫ s in (0 : ℝ)..1, (ψ s : ℂ) * e (l * s ^ 2)

theorem hasDerivAt_e_comp {g : ℝ → ℝ} {g' s : ℝ} (hg : HasDerivAt g g' s) :
    HasDerivAt (fun t => e (g t)) (e (g s) * (2 * Real.pi * Complex.I * g')) s := by
  unfold e
  have h1 : HasDerivAt (fun t => ((g t : ℝ) : ℂ)) (g' : ℂ) s := hg.ofReal_comp
  have h2 := (h1.const_mul (2 * Real.pi * Complex.I)).cexp
  convert h2 using 1

theorem ψ_nonneg (s : ℝ) : 0 ≤ ψ s := by unfold ψ; positivity

theorem ψ_le_one (s : ℝ) : ψ s ≤ 1 := by unfold ψ; exact Real.sin_sq_le_one _

theorem norm_ψ_e (s t : ℝ) : ‖(ψ s : ℂ) * e t‖ = ψ s := by
  rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ψ_nonneg s)]

/-- `∫_0^1 ψ = 1/2`. -/
theorem integral_ψ : ∫ s in (0 : ℝ)..1, ψ s = 1 / 2 := by
  unfold ψ
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) hpi, integral_sin_sq]
  simp only [mul_zero, mul_one, Real.sin_zero, Real.sin_pi, Real.cos_zero, Real.cos_pi,
    smul_eq_mul]
  field_simp
  ring

/-- `‖F(λ)‖ ≤ 1/2`. -/
theorem norm_Fk_le_half (l : ℝ) : ‖Fk l‖ ≤ 1 / 2 := by
  unfold Fk
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (le_of_eq ?_)
  simp_rw [norm_ψ_e]
  exact integral_ψ

/-- `h(s) = sin²(πs)/s`. -/
noncomputable def hk (s : ℝ) : ℝ := Real.sin (Real.pi * s) ^ 2 / s

/-- `h'(s) = (2π s sin(πs) cos(πs) - sin²(πs))/s²`. -/
noncomputable def hk' (s : ℝ) : ℝ :=
  (2 * Real.pi * s * Real.sin (Real.pi * s) * Real.cos (Real.pi * s) -
    Real.sin (Real.pi * s) ^ 2) / s ^ 2

theorem hasDerivAt_hk {s : ℝ} (hs : s ≠ 0) : HasDerivAt hk (hk' s) s := by
  have h1 : HasDerivAt (fun t => Real.sin (Real.pi * t))
      (Real.cos (Real.pi * s) * Real.pi) s := by
    simpa using ((hasDerivAt_id' s).const_mul Real.pi).sin
  have h2 := (h1.fun_pow 2).div (hasDerivAt_id' s) hs
  unfold hk hk'
  convert h2 using 1
  simp
  ring

theorem abs_hk'_le_small {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 2) : |hk' s| ≤ 2 * Real.pi ^ 2 := by
  have hpi := Real.pi_pos
  have hx0 : 0 ≤ Real.pi * s := by positivity
  have hxle : Real.pi * s ≤ Real.pi / 2 := by nlinarith
  have hsin0 : 0 ≤ Real.sin (Real.pi * s) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith)
  have hsinle : Real.sin (Real.pi * s) ≤ Real.pi * s := Real.sin_le hx0
  have hcos0 : 0 ≤ Real.cos (Real.pi * s) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hxle
  have hcosle : Real.cos (Real.pi * s) ≤ 1 := Real.cos_le_one _
  set A := 2 * Real.pi * s * Real.sin (Real.pi * s) * Real.cos (Real.pi * s)
  set B := Real.sin (Real.pi * s) ^ 2
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hA : A ≤ 2 * Real.pi ^ 2 * s ^ 2 := by
    have : Real.sin (Real.pi * s) * Real.cos (Real.pi * s) ≤ Real.pi * s := by
      calc Real.sin (Real.pi * s) * Real.cos (Real.pi * s) ≤ Real.sin (Real.pi * s) * 1 :=
            mul_le_mul_of_nonneg_left hcosle hsin0
        _ ≤ Real.pi * s := by linarith
    have h2 : A = 2 * Real.pi * s * (Real.sin (Real.pi * s) * Real.cos (Real.pi * s)) := by
      simp only [A]; ring
    rw [h2]
    have : 2 * Real.pi * s * (Real.sin (Real.pi * s) * Real.cos (Real.pi * s)) ≤
        2 * Real.pi * s * (Real.pi * s) := mul_le_mul_of_nonneg_left this (by positivity)
    nlinarith
  have hB : B ≤ Real.pi ^ 2 * s ^ 2 := by
    simp only [B]
    have := pow_le_pow_left₀ hsin0 hsinle 2
    nlinarith
  unfold hk'
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < s ^ 2), div_le_iff₀ (by positivity)]
  rw [abs_le]
  constructor <;> nlinarith

theorem abs_hk'_le_large {s : ℝ} (hs : 1 / 2 ≤ s) : |hk' s| ≤ 2 * Real.pi + 4 := by
  have hpi := Real.pi_pos
  have hs0 : 0 < s := by linarith
  unfold hk'
  set A := 2 * Real.pi * s * Real.sin (Real.pi * s) * Real.cos (Real.pi * s)
  set B := Real.sin (Real.pi * s) ^ 2
  have hA : |A| ≤ Real.pi * s := by
    have h2 : A = Real.pi * s * Real.sin (2 * (Real.pi * s)) := by
      simp only [A]
      rw [Real.sin_two_mul]
      ring
    rw [h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi * s)]
    have := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (2 * (Real.pi * s)))
      (by positivity : (0 : ℝ) ≤ Real.pi * s)
    linarith
  have hB0 : 0 ≤ B := by positivity
  have hB : B ≤ 1 := Real.sin_sq_le_one _
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < s ^ 2), div_le_iff₀ (by positivity)]
  have hAB : |A - B| ≤ Real.pi * s + 1 := by
    rw [abs_le] at hA ⊢
    constructor <;> linarith [hA.1, hA.2]
  have hs2 : (1 : ℝ) / 4 ≤ s ^ 2 := by nlinarith
  have h3 : Real.pi * s ≤ 2 * Real.pi * s ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hpi.le hs0.le) (by linarith : (0 : ℝ) ≤ 2 * s - 1)]
  linarith

/-- **Decay of the kernel.** `‖F(λ)‖ ≤ (7/4)/|λ|` for `|λ| ≥ 7/2`. -/
theorem norm_Fk_le {l : ℝ} (hl : 7 / 2 ≤ |l|) : ‖Fk l‖ ≤ 7 / 4 / |l| := by
  have hpi := Real.pi_pos
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d4
  have hL : 0 < |l| := by linarith
  have hl0 : l ≠ 0 := abs_pos.mp hL
  set δ : ℝ := 1 / l ^ 2 with hδ
  have hl2 : l ^ 2 = |l| ^ 2 := (sq_abs l).symm
  have hδpos : 0 < δ := by positivity
  have hδle : δ ≤ 4 / 49 := by
    rw [hδ, hl2, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hδhalf : δ ≤ 1 / 2 := by linarith
  -- split `[0, 1] = [0, δ] ∪ [δ, 1]`
  have hcont : Continuous fun s : ℝ => (ψ s : ℂ) * e (l * s ^ 2) := by
    unfold ψ
    fun_prop
  have hsplit : Fk l = (∫ s in (0 : ℝ)..δ, (ψ s : ℂ) * e (l * s ^ 2)) +
      ∫ s in δ..1, (ψ s : ℂ) * e (l * s ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)).symm
  -- the piece `[0, δ]`
  have hsmall : ‖∫ s in (0 : ℝ)..δ, (ψ s : ℂ) * e (l * s ^ 2)‖ ≤ δ := by
    have hb : ∀ s ∈ Set.uIoc (0 : ℝ) δ, ‖(ψ s : ℂ) * e (l * s ^ 2)‖ ≤ 1 := fun s _ => by
      rw [norm_ψ_e]; exact ψ_le_one s
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
    simpa [abs_of_pos hδpos] using h
  -- integration by parts on `[δ, 1]`
  set c : ℂ := 1 / (4 * Real.pi * Complex.I * l) with hc
  have hc_norm : ‖c‖ = 1 / (4 * Real.pi * |l|) := by
    rw [hc, norm_div, norm_one]
    congr 1
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpi]
    norm_num
  have hpos : ∀ s ∈ Set.uIcc δ 1, 0 < s := by
    intro s hs
    rw [Set.uIcc_of_le (by linarith)] at hs
    linarith [hs.1]
  have hu : ∀ s ∈ Set.uIcc δ 1, HasDerivAt (fun t => ((hk t : ℝ) : ℂ)) ((hk' s : ℝ) : ℂ) s :=
    fun s hs => (hasDerivAt_hk (hpos s hs).ne').ofReal_comp
  have hv : ∀ s ∈ Set.uIcc δ 1, HasDerivAt (fun t => e (l * t ^ 2) * c)
      ((s : ℂ) * e (l * s ^ 2)) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ => l * t ^ 2) (l * (2 * s)) s := by
      simpa using ((hasDerivAt_id' s).fun_pow 2).const_mul l
    have h2 := (hasDerivAt_e_comp h1).mul_const c
    convert h2 using 1
    rw [hc]
    field_simp
    push_cast
    ring
  have hu'int : IntervalIntegrable (fun s => ((hk' s : ℝ) : ℂ)) volume δ 1 := by
    apply ContinuousOn.intervalIntegrable
    intro s hs
    have hs0 := hpos s hs
    unfold hk'
    apply ContinuousAt.continuousWithinAt
    have : (s ^ 2 : ℝ) ≠ 0 := by positivity
    fun_prop (disch := assumption)
  have hv'int : IntervalIntegrable (fun s : ℝ => (s : ℂ) * e (l * s ^ 2)) volume δ 1 :=
    (by fun_prop : Continuous fun s : ℝ => (s : ℂ) * e (l * s ^ 2)).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'int hv'int
  have hcongr : ∫ s in δ..1, (ψ s : ℂ) * e (l * s ^ 2) =
      ∫ s in δ..1, ((hk s : ℝ) : ℂ) * ((s : ℂ) * e (l * s ^ 2)) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs0 := hpos s hs
    unfold hk ψ
    push_cast
    field_simp
  rw [hcongr, hibp] at hsplit
  -- boundary terms
  have hk1 : hk 1 = 0 := by simp [hk]
  have hkδ : |hk δ| ≤ Real.pi ^ 2 * δ := by
    unfold hk
    rw [abs_div, abs_of_pos hδpos, abs_of_nonneg (sq_nonneg _), div_le_iff₀ hδpos]
    have := Real.abs_sin_le_abs (x := Real.pi * δ)
    rw [abs_of_pos (by positivity : 0 < Real.pi * δ)] at this
    have h2 := pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [sq_abs] at h2
    nlinarith
  have hbdry : ‖((hk 1 : ℝ) : ℂ) * (e (l * 1 ^ 2) * c) - ((hk δ : ℝ) : ℂ) * (e (l * δ ^ 2) * c)‖ ≤
      Real.pi ^ 2 * δ * (1 / (4 * Real.pi * |l|)) := by
    rw [hk1]
    simp only [Complex.ofReal_zero, zero_mul, zero_sub, norm_neg, norm_mul, norm_e, one_mul,
      Complex.norm_real, Real.norm_eq_abs, hc_norm]
    exact mul_le_mul_of_nonneg_right hkδ (by positivity)
  -- the derivative term
  have hderiv : ‖∫ s in δ..1, ((hk' s : ℝ) : ℂ) * (e (l * s ^ 2) * c)‖ ≤
      (Real.pi ^ 2 + Real.pi + 2) * (1 / (4 * Real.pi * |l|)) := by
    have hcont2 : IntervalIntegrable (fun s => ((hk' s : ℝ) : ℂ) * (e (l * s ^ 2) * c))
        volume δ 1 := by
      refine hu'int.mul_continuousOn ?_
      exact (by fun_prop : Continuous fun s : ℝ => e (l * s ^ 2) * c).continuousOn
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (a := δ) (b := 1 / 2)
      (c := 1) (hcont2.mono_set (by
        rw [Set.uIcc_of_le hδhalf, Set.uIcc_of_le (by linarith)]
        exact Set.Icc_subset_Icc le_rfl (by norm_num)))
      (hcont2.mono_set (by
        rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1), Set.uIcc_of_le (by linarith)]
        exact Set.Icc_subset_Icc (by linarith) le_rfl))
    rw [← hsplit2]
    have h1 : ‖∫ s in δ..1 / 2, ((hk' s : ℝ) : ℂ) * (e (l * s ^ 2) * c)‖ ≤
        2 * Real.pi ^ 2 * (1 / (4 * Real.pi * |l|)) * |1 / 2 - δ| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      rw [Set.uIoc_of_le hδhalf] at hs
      rw [norm_mul, norm_mul, norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs, hc_norm]
      exact mul_le_mul_of_nonneg_right (abs_hk'_le_small (by linarith [hs.1]) hs.2)
        (by positivity)
    have h2 : ‖∫ s in 1 / 2..1, ((hk' s : ℝ) : ℂ) * (e (l * s ^ 2) * c)‖ ≤
        (2 * Real.pi + 4) * (1 / (4 * Real.pi * |l|)) * |1 - 1 / 2| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      rw [Set.uIoc_of_le (by norm_num)] at hs
      rw [norm_mul, norm_mul, norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs, hc_norm]
      exact mul_le_mul_of_nonneg_right (abs_hk'_le_large hs.1.le) (by positivity)
    have hlen1 : |1 / 2 - δ| ≤ 1 / 2 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hlen2 : |(1 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
    rw [hlen2] at h2
    have hK : 0 ≤ 1 / (4 * Real.pi * |l|) := by positivity
    have h1' : 2 * Real.pi ^ 2 * (1 / (4 * Real.pi * |l|)) * |1 / 2 - δ| ≤
        2 * Real.pi ^ 2 * (1 / (4 * Real.pi * |l|)) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hlen1 (by positivity)
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ 2 * Real.pi ^ 2 * (1 / (4 * Real.pi * |l|)) * (1 / 2) +
          (2 * Real.pi + 4) * (1 / (4 * Real.pi * |l|)) * (1 / 2) := by linarith
      _ = (Real.pi ^ 2 + Real.pi + 2) * (1 / (4 * Real.pi * |l|)) := by ring
  -- assemble
  have htot : ‖Fk l‖ ≤ δ + Real.pi ^ 2 * δ * (1 / (4 * Real.pi * |l|)) +
      (Real.pi ^ 2 + Real.pi + 2) * (1 / (4 * Real.pi * |l|)) := by
    rw [hsplit]
    calc _ ≤ ‖∫ s in (0 : ℝ)..δ, (ψ s : ℂ) * e (l * s ^ 2)‖ +
          (‖((hk 1 : ℝ) : ℂ) * (e (l * 1 ^ 2) * c) - ((hk δ : ℝ) : ℂ) * (e (l * δ ^ 2) * c)‖ +
            ‖∫ s in δ..1, ((hk' s : ℝ) : ℂ) * (e (l * s ^ 2) * c)‖) := by
          refine (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
      _ ≤ _ := by linarith
  -- the numerics: `δ + π²δ/(4π|λ|) + (π² + π + 2)/(4π|λ|) ≤ (7/4)/|λ|`
  refine htot.trans ?_
  have hδL : δ * |l| = 1 / |l| := by
    rw [hδ, hl2]
    field_simp
  have hinvL : 1 / |l| ≤ 2 / 7 := by
    rw [div_le_div_iff₀ hL (by norm_num)]
    linarith
  rw [div_eq_mul_one_div (7 / 4 : ℝ) |l|]
  have key : δ * |l| + Real.pi ^ 2 * δ * (1 / (4 * Real.pi)) +
      (Real.pi ^ 2 + Real.pi + 2) * (1 / (4 * Real.pi)) ≤ 7 / 4 := by
    have e1 : Real.pi ^ 2 * δ * (1 / (4 * Real.pi)) = Real.pi * δ / 4 := by
      field_simp
    have e2 : (Real.pi ^ 2 + Real.pi + 2) * (1 / (4 * Real.pi)) =
        Real.pi / 4 + 1 / 4 + 1 / (2 * Real.pi) := by
      field_simp
      ring
    rw [e1, e2, hδL]
    have h3 : 1 / (2 * Real.pi) ≤ 1 / (2 * 3.14) := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    have h4 : Real.pi * δ / 4 ≤ 3.1416 * (4 / 49) / 4 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul hpi2.le hδle hδpos.le (by norm_num)
    norm_num at h3 h4 hinvL ⊢
    linarith
  have hfac : δ + Real.pi ^ 2 * δ * (1 / (4 * Real.pi * |l|)) +
      (Real.pi ^ 2 + Real.pi + 2) * (1 / (4 * Real.pi * |l|)) =
      (δ * |l| + Real.pi ^ 2 * δ * (1 / (4 * Real.pi)) +
        (Real.pi ^ 2 + Real.pi + 2) * (1 / (4 * Real.pi))) * (1 / |l|) := by
    field_simp
  rw [hfac]
  exact mul_le_mul_of_nonneg_right key (by positivity)

end TwoPrimesSquare
