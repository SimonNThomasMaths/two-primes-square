module

public import TwoPrimesSquare.CircleMethod.MajorArc.Gauss
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The singular integral

`∫_ℝ S₀(β)² X F(βN) e(−Nβ) dβ = x X j(ν)` (`integral_Mterm`), and the truncation to
`[−L, L]` costs at most `X/(4NL²)` when `LN ≥ 7/2` (`Jarc_tail`).

**Proof.** `S₀(β)² = x² 𝓕k(−βx)`, where `k = η₊ ⋆ η₊` (so `k(t) = kfun(t)` for `t ≥ 0`, and
`0` for `t < 0`). Writing `F(βN) = ∫_0^1 ψ(s) e(βNs²) ds` and exchanging the integrals,
the `β`-integral becomes `(1/x) 𝓕⁻(𝓕k)(N(1 − s²)/x) = (1/x) kfun(ν(1 − s²))` by Fourier
inversion (Mathlib's `Integrable.fourierInv_fourier_eq`). `𝓕k = (𝓕η₊)²` is integrable since
`|𝓕η₊(ξ)| ≤ min(1.26, 1/(π|ξ|))`. For the tail, `|S₀(β)| ≤ 1/(π|β|)` and
`|F(λ)| ≤ (7/4)/|λ|` give `|integrand| ≤ 7X/(4π²N|β|³)`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TwoPrimesSquare

open MeasureTheory Filter Topology
open scoped FourierTransform

/-- `k = η₊ ⋆ η₊`. -/
noncomputable def kP : ℝ → ℂ := convolution etaP etaP (ContinuousLinearMap.mul ℂ ℂ) volume

theorem kP_eq (t : ℝ) : kP t = (kfun (max t 0) : ℂ) := by
  unfold kP
  rw [convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  have hpt : ∀ u, etaP u * etaP (t - u) =
      (Set.Ioo 0 t).indicator (fun u => ((η u * η (t - u) : ℝ) : ℂ)) u := by
    intro u
    unfold etaP η
    by_cases h1 : 0 < u
    · by_cases h2 : u < t
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr h1),
          Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith)),
          Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨h1, h2⟩), Complex.ofReal_mul]
      · rw [Set.indicator_of_notMem (show t - u ∉ Set.Ioi 0 by simp only [Set.mem_Ioi]; linarith),
          mul_zero, Set.indicator_of_notMem (show u ∉ Set.Ioo 0 t by
            simp only [Set.mem_Ioo, not_and, not_lt]; intro _; linarith)]
    · rw [Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) by simpa using h1), zero_mul,
        Set.indicator_of_notMem (show u ∉ Set.Ioo 0 t by
          simp only [Set.mem_Ioo, not_and]; intro h; linarith)]
  simp_rw [hpt]
  rw [integral_indicator measurableSet_Ioo]
  rcases le_or_gt t 0 with ht | ht
  · rw [max_eq_right ht, Set.Ioo_eq_empty (by linarith), Measure.restrict_empty,
      integral_zero_measure]
    unfold kfun
    simp
  · rw [max_eq_left ht.le, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_ofReal]
    rfl

theorem continuous_kP : Continuous kP := by
  have : kP = fun t => ((kfun (max t 0) : ℝ) : ℂ) := funext kP_eq
  rw [this]
  exact Complex.continuous_ofReal.comp (continuous_kfun.comp (continuous_id.max continuous_const))

theorem integrable_kP : Integrable kP :=
  integrable_etaP.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ) integrable_etaP

theorem fourier_kP (ξ : ℝ) : 𝓕 kP ξ = 𝓕 etaP ξ ^ 2 := by
  unfold kP
  rw [Real.fourier_mul_convolution_eq integrable_etaP integrable_etaP, sq]

theorem norm_fourier_kP_le (ξ : ℝ) : ‖𝓕 kP ξ‖ ≤ 4 / (1 + ξ ^ 2) := by
  rw [fourier_kP, norm_pow, le_div_iff₀ (by positivity)]
  have h1 := norm_fourier_etaP_le ξ
  have h0 := norm_nonneg (𝓕 etaP ξ)
  have hsq : ξ ^ 2 = |ξ| ^ 2 := (sq_abs ξ).symm
  rcases le_or_gt |ξ| 1 with hξ | hξ
  · have hξ2 : ξ ^ 2 ≤ 1 := by
      rw [hsq]; nlinarith [abs_nonneg ξ]
    have h2 : ‖𝓕 etaP ξ‖ ^ 2 ≤ (126 / 100) ^ 2 := pow_le_pow_left₀ h0 h1 2
    nlinarith
  · have hne : ξ ≠ 0 := by
      intro h; rw [h, abs_zero] at hξ; linarith
    have h2 := norm_fourier_etaP_le_inv hne
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hpx : 0 < Real.pi * |ξ| := by positivity
    have h3 : ‖𝓕 etaP ξ‖ * (Real.pi * |ξ|) ≤ 1 := by
      rw [le_div_iff₀ hpx] at h2; exact h2
    have h4 : (‖𝓕 etaP ξ‖ * |ξ|) * 3 ≤ 1 := by
      have : ‖𝓕 etaP ξ‖ * |ξ| * 3 ≤ ‖𝓕 etaP ξ‖ * |ξ| * Real.pi :=
        mul_le_mul_of_nonneg_left hpi.le (by positivity)
      nlinarith
    have h5 : ‖𝓕 etaP ξ‖ * |ξ| ≤ 1 / 3 := by linarith
    have h6 : ‖𝓕 etaP ξ‖ ≤ ‖𝓕 etaP ξ‖ * |ξ| := le_mul_of_one_le_right h0 hξ.le
    have h7 : (‖𝓕 etaP ξ‖ * |ξ|) ^ 2 ≤ (1 / 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h5 2
    have h8 : ‖𝓕 etaP ξ‖ ^ 2 ≤ (‖𝓕 etaP ξ‖ * |ξ|) ^ 2 := pow_le_pow_left₀ h0 h6 2
    rw [hsq]
    nlinarith

theorem continuous_fourier_kP : Continuous (𝓕 kP) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) integrable_kP

theorem integrable_fourier_kP : Integrable (𝓕 kP) := by
  refine ((integrable_inv_one_add_sq).const_mul 4).mono'
    continuous_fourier_kP.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
  calc ‖𝓕 kP ξ‖ ≤ 4 / (1 + ξ ^ 2) := norm_fourier_kP_le ξ
    _ = 4 * (1 + ξ ^ 2)⁻¹ := by ring

/-- **Fourier inversion for `k`.** -/
theorem fourier_inversion_kP (y : ℝ) : ∫ ξ, 𝓕 kP ξ * e (ξ * y) = kP y := by
  have h := integrable_kP.fourierInv_fourier_eq integrable_fourier_kP
    (v := y) continuous_kP.continuousAt
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq] at h
  rw [← h]
  congr 1
  ext ξ
  rw [Circle.smul_def, fourierChar_eq_e, smul_eq_mul, mul_comm]
  congr 2
  ring

theorem continuous_Fk : Continuous Fk := by
  unfold Fk
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by
      have : Continuous fun p : ℝ × ℝ => (ψ p.2 : ℂ) * e (p.1 * p.2 ^ 2) :=
        (Complex.continuous_ofReal.comp (continuous_ψ.comp continuous_snd)).mul
          (continuous_e.comp (by fun_prop))
      exact this) 0 1

theorem continuous_Mterm (N : ℕ) : Continuous (Mterm N) := by
  unfold Mterm
  exact (((continuous_S0 N).pow 2).mul (continuous_const.mul
    (continuous_Fk.comp (by fun_prop)))).mul (continuous_e.comp (by fun_prop))

theorem Mterm_eq (N : ℕ) (β : ℝ) :
    Mterm N β = (x N : ℂ) ^ 2 * 𝓕 kP (-(β * x N)) * ((X N : ℂ) * Fk (β * N)) *
      e (-((N : ℝ) * β)) := by
  unfold Mterm
  rw [S0_eq, fourier_kP]
  ring

theorem integrable_Mterm {N : ℕ} (hN : 0 < N) : Integrable (Mterm N) := by
  have hx := x_pos hN
  have h1 : Integrable fun β : ℝ => 𝓕 kP (β * (-x N)) :=
    integrable_fourier_kP.comp_mul_right' (by linarith)
  refine ((h1.norm).const_mul (x N ^ 2 * X N)).mono' (continuous_Mterm N).aestronglyMeasurable
    (ae_of_all _ fun β => ?_)
  rw [Mterm_eq, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_e, mul_one,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx,
    abs_of_nonneg (show 0 ≤ X N from Real.sqrt_nonneg _)]
  have hFk := norm_Fk_le_half (β * N)
  rw [show -(β * x N) = β * -x N by ring]
  have hX : 0 ≤ X N := Real.sqrt_nonneg _
  have hn := norm_nonneg (𝓕 kP (β * -x N))
  calc x N ^ 2 * ‖𝓕 kP (β * -x N)‖ * (X N * ‖Fk (β * N)‖)
      ≤ x N ^ 2 * ‖𝓕 kP (β * -x N)‖ * (X N * 1) := by gcongr; linarith
    _ = x N ^ 2 * X N * ‖𝓕 kP (β * -x N)‖ := by ring

/-- **The singular integral.** `∫_ℝ S₀(β)² X F(βN) e(−Nβ) dβ = x X j(ν)`. -/
theorem integral_Mterm {N : ℕ} (hN : 0 < N) :
    ∫ β, Mterm N β = ((x N * X N * jnu : ℝ) : ℂ) := by
  have hx := x_pos hN
  have hxne : x N ≠ 0 := hx.ne'
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hNx : (N : ℝ) / x N = nu := by unfold x; field_simp
  -- the integrand as a parametric integral
  set G : ℝ → ℝ → ℂ := fun β s =>
    𝓕 kP (-(β * x N)) * ((ψ s : ℂ) * e (-(β * ((N : ℝ) * (1 - s ^ 2))))) with hG
  have hpt : ∀ β, Mterm N β =
      ((x N ^ 2 * X N : ℝ) : ℂ) * ∫ s in Set.Ioc (0 : ℝ) 1, G β s := by
    intro β
    have hG' : (fun s => G β s) = fun s => (𝓕 kP (-(β * x N)) * e (-((N : ℝ) * β))) *
        ((ψ s : ℂ) * e (β * N * s ^ 2)) := by
      ext s
      rw [hG]
      simp only
      have he : e (β * N * s ^ 2) * e (-((N : ℝ) * β)) = e (-(β * ((N : ℝ) * (1 - s ^ 2)))) := by
        rw [← e_add]; exact congrArg e (by ring)
      rw [← he]
      ring
    rw [hG', integral_const_mul, Mterm_eq]
    unfold Fk
    rw [intervalIntegral.integral_of_le zero_le_one]
    push_cast
    ring
  -- Fubini
  have hint : Integrable (Function.uncurry G)
      (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    have h1 : Integrable fun β : ℝ => ‖𝓕 kP (β * (-x N))‖ :=
      (integrable_fourier_kP.comp_mul_right' (by linarith)).norm
    have h2 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      integrable_const 1
    have hcont : Continuous (Function.uncurry G) := by
      rw [hG]
      exact (continuous_fourier_kP.comp (by fun_prop)).mul
        ((Complex.continuous_ofReal.comp (continuous_ψ.comp continuous_snd)).mul
          (continuous_e.comp (by fun_prop)))
    refine (h1.mul_prod h2).mono' hcont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    obtain ⟨β, s⟩ := p
    simp only [Function.uncurry_apply_pair, hG, mul_one]
    rw [norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (ψ_nonneg s), show -(β * x N) = β * -x N by ring]
    exact mul_le_of_le_one_right (norm_nonneg _) (ψ_le_one s)
  have hswap := integral_integral_swap hint
  -- the inner integral by Fourier inversion
  have hinner : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∫ β, G β s =
      ((ψ s * (1 / x N) * kfun (nu * (1 - s ^ 2)) : ℝ) : ℂ) := by
    intro s hs
    have hs1 : s ≤ 1 := hs.2
    have hs0 : 0 < s := hs.1
    set y : ℝ := (N : ℝ) * (1 - s ^ 2) / x N with hy
    have hy0 : 0 ≤ y := by
      rw [hy]; apply div_nonneg _ hx.le
      apply mul_nonneg hNR.le; nlinarith
    have hyν : y = nu * (1 - s ^ 2) := by rw [hy, mul_div_right_comm, hNx]
    have hcomp := Measure.integral_comp_mul_left (fun ξ => 𝓕 kP ξ * e (ξ * y)) (-x N)
    have hrw : (fun β => G β s) = fun β => (ψ s : ℂ) * (𝓕 kP (-x N * β) * e (-x N * β * y)) := by
      ext β
      rw [hG]
      simp only
      rw [show -(β * x N) = -x N * β by ring,
        show -x N * β * y = -(β * ((N : ℝ) * (1 - s ^ 2))) by rw [hy]; field_simp]
      ring
    rw [hrw, integral_const_mul, hcomp, fourier_inversion_kP, kP_eq, max_eq_left hy0, hyν]
    rw [abs_inv, abs_neg, abs_of_pos hx]
    push_cast
    rw [Complex.real_smul]
    push_cast
    ring
  have hjnu : ((jnu : ℝ) : ℂ) =
      ∫ s in Set.Ioc (0 : ℝ) 1, ((ψ s * kfun (nu * (1 - s ^ 2)) : ℝ) : ℂ) := by
    unfold jnu
    rw [intervalIntegral.integral_of_le zero_le_one, integral_complex_ofReal]
  calc ∫ β, Mterm N β
      = ∫ β, ((x N ^ 2 * X N : ℝ) : ℂ) * ∫ s in Set.Ioc (0 : ℝ) 1, G β s := by
        congr 1; ext β; exact hpt β
    _ = ((x N ^ 2 * X N : ℝ) : ℂ) * ∫ s in Set.Ioc (0 : ℝ) 1, ∫ β, G β s := by
        rw [integral_const_mul, hswap]
    _ = ((x N ^ 2 * X N : ℝ) : ℂ) *
          ∫ s in Set.Ioc (0 : ℝ) 1, ((ψ s * (1 / x N) * kfun (nu * (1 - s ^ 2)) : ℝ) : ℂ) := by
        congr 1
        exact setIntegral_congr_fun measurableSet_Ioc hinner
    _ = ((x N * X N * jnu : ℝ) : ℂ) := by
        have h1 : ((x N * X N * jnu : ℝ) : ℂ) = ((x N * X N : ℝ) : ℂ) * (jnu : ℂ) := by
          push_cast; ring
        rw [h1, hjnu, ← integral_const_mul, ← integral_const_mul]
        congr 1
        ext s
        push_cast
        field_simp

/-- The integrand of the singular integral decays like `|β|^{-3}`. -/
theorem norm_Mterm_le {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 7 / 2 ≤ |β * N|) :
    ‖Mterm N β‖ ≤ 7 * X N / (4 * Real.pi ^ 2 * N) * (|β| ^ 3)⁻¹ := by
  have hx := x_pos hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hβ0 : β ≠ 0 := by
    intro h; rw [h, zero_mul, abs_zero] at hβ; linarith
  have hb : 0 < |β| := abs_pos.mpr hβ0
  have hpi := Real.pi_pos
  have hS : ‖S0 N β‖ ≤ 1 / (Real.pi * |β|) := by
    rw [S0_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
    have hne : -(β * x N) ≠ 0 := by
      have := mul_ne_zero hβ0 hx.ne'; exact neg_ne_zero.mpr this
    have h1 := norm_fourier_etaP_le_inv hne
    rw [abs_neg, abs_mul, abs_of_pos hx] at h1
    calc x N * ‖𝓕 etaP (-(β * x N))‖ ≤ x N * (1 / (Real.pi * (|β| * x N))) :=
          mul_le_mul_of_nonneg_left h1 hx.le
      _ = 1 / (Real.pi * |β|) := by field_simp
  have hF := norm_Fk_le hβ
  rw [abs_mul, Nat.abs_cast] at hF
  unfold Mterm
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ X N from Real.sqrt_nonneg _)]
  have hX : 0 ≤ X N := Real.sqrt_nonneg _
  have hS2 : ‖S0 N β‖ ^ 2 ≤ (1 / (Real.pi * |β|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hS 2
  calc ‖S0 N β‖ ^ 2 * (X N * ‖Fk (β * N)‖)
      ≤ (1 / (Real.pi * |β|)) ^ 2 * (X N * (7 / 4 / (|β| * N))) := by
        gcongr
    _ = 7 * X N / (4 * Real.pi ^ 2 * N) * (|β| ^ 3)⁻¹ := by
        field_simp

/-- **Completing the singular integral.** -/
theorem Jarc_tail {N : ℕ} (hN : 10 ^ 36 ≤ N) {L : ℝ} (hL : 0 < L) (hLN : 7 / 2 ≤ L * N) :
    ‖Jarc N L - ((x N * X N * jnu : ℝ) : ℂ)‖ ≤ X N / (4 * N * L ^ 2) := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hX : 0 ≤ X N := Real.sqrt_nonneg _
  have hI := integrable_Mterm hN0
  rw [← integral_Mterm hN0]
  set C : ℝ := 7 * X N / (4 * Real.pi ^ 2 * N) with hC
  have hC0 : 0 ≤ C := by positivity
  -- `J(∞) − J(L) = ∫_{Ioi L} + ∫_{Iic (−L)}`
  have hsplit : (∫ β, Mterm N β) - Jarc N L =
      (∫ β in Set.Ioi L, Mterm N β) + ∫ β in Set.Ioi L, Mterm N (-β) := by
    unfold Jarc
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := L) hI.integrableOn hI.integrableOn,
      ← intervalIntegral.integral_Iic_sub_Iic hI.integrableOn hI.integrableOn,
      integral_comp_neg_Ioi]
    ring
  -- the bound on `Ioi L`
  have hg : IntegrableOn (fun t : ℝ => C * t ^ (-3 : ℝ)) (Set.Ioi L) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hL).const_mul C
  have hval : ∫ t in Set.Ioi L, C * t ^ (-3 : ℝ) = C / (2 * L ^ 2) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hL]
    rw [show (-3 : ℝ) + 1 = -2 by norm_num, Real.rpow_neg hL.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have hpoint : ∀ t ∈ Set.Ioi L, ‖Mterm N t‖ ≤ C * t ^ (-3 : ℝ) ∧
      ‖Mterm N (-t)‖ ≤ C * t ^ (-3 : ℝ) := by
    intro t ht
    have ht0 : 0 < t := lt_trans hL ht
    have htN : 7 / 2 ≤ |t * N| := by
      rw [abs_of_pos (by positivity)]
      nlinarith [Set.mem_Ioi.mp ht]
    have htN' : 7 / 2 ≤ |-t * N| := by rwa [neg_mul, abs_neg]
    have hr : t ^ (-3 : ℝ) = (|t| ^ 3)⁻¹ := by
      rw [abs_of_pos ht0, Real.rpow_neg ht0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hr' : t ^ (-3 : ℝ) = (|-t| ^ 3)⁻¹ := by rw [abs_neg]; exact hr
    exact ⟨hr ▸ norm_Mterm_le hN0 htN, hr' ▸ norm_Mterm_le hN0 htN'⟩
  have hb1 : ‖∫ β in Set.Ioi L, Mterm N β‖ ≤ C / (2 * L ^ 2) := by
    rw [← hval]
    exact norm_integral_le_of_norm_le hg
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => (hpoint t ht).1))
  have hb2 : ‖∫ β in Set.Ioi L, Mterm N (-β)‖ ≤ C / (2 * L ^ 2) := by
    rw [← hval]
    exact norm_integral_le_of_norm_le hg
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => (hpoint t ht).2))
  rw [← norm_neg, neg_sub, hsplit]
  refine (norm_add_le _ _).trans ?_
  have hfin : C / (2 * L ^ 2) + C / (2 * L ^ 2) ≤ X N / (4 * N * L ^ 2) := by
    have hpi2 : 7 ≤ Real.pi ^ 2 := by nlinarith
    have hsum : C / (2 * L ^ 2) + C / (2 * L ^ 2) =
        7 / Real.pi ^ 2 * (X N / (4 * N * L ^ 2)) := by
      rw [hC]; field_simp; ring
    rw [hsum]
    have h7 : 7 / Real.pi ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hpi2
    have hpos : 0 ≤ X N / (4 * N * L ^ 2) := by positivity
    nlinarith
  linarith

end TwoPrimesSquare
