module

public import TwoPrimesSquare.CircleMethod.TBound.Kernel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv

/-!
# `T` near a rational with small denominator

For `1 ≤ q ≤ M = ⌊√N⌋`, an integer `a` and real `β`:

`‖T(a/q + β) − (G(a,q)/q) · X · F(βN)‖ ≤ q ((X + q)(π/X + 4π|β|(X + q)) + 2π²q²/X²)`

(`norm_T_sub_main_le`), where `G` is the quadratic Gauss sum and `F` the kernel of
`Kernel.lean`.

**Method.** Split `m ≤ M` into the residue classes `m = b + qj`, `1 ≤ b ≤ q`. On a class,
`e(am²/q) = e(ab²/q)` and the remaining sum is `∑_j φ(b + qj)` with
`φ(u) = ψ(u/X) e(βu²)`. Compare it with `(1/q) ∫_0^X φ = X F(βN)/q`, one unit interval at a
time, using the mean value inequality and `|φ'(u)| ≤ π/X + 4π|β|u`. The two ends of the
class contribute at most `2π²q²/X²`, because `ψ(u/X) ≤ (π u/X)²` near `0` and near `X`.
No Fourier analysis is needed.

Everything in this file is proved.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TwoPrimesSquare

open Finset MeasureTheory

/-! ### Sums against integrals -/

theorem norm_sub_integral_le {f f' : ℝ → ℂ} {C : ℝ} (j : ℝ)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hb : ∀ t ∈ Set.Icc j (j + 1), ‖f' t‖ ≤ C) :
    ‖f j - ∫ t in j..j + 1, f t‖ ≤ C := by
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb j ⟨le_rfl, by linarith⟩)
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := f') (a := j)
    (b := j + 1) (C := C) (fun t _ => (hf t).hasDerivWithinAt)
    (fun t ht => hb t (Set.Ico_subset_Icc_self ht))
  have heq : f j - ∫ t in j..j + 1, f t = ∫ t in j..j + 1, (f j - f t) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _),
      intervalIntegral.integral_const]
    simp
  rw [heq]
  have hbound : ∀ t ∈ Set.uIoc j (j + 1), ‖f j - f t‖ ≤ C := by
    intro t ht
    rw [Set.uIoc_of_le (by linarith)] at ht
    rw [norm_sub_rev]
    have := hmv t ⟨ht.1.le, ht.2⟩
    nlinarith [ht.2]
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa using this

theorem norm_sum_sub_integral_le {f f' : ℝ → ℂ} {C : ℝ} (n : ℕ)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hb : ∀ t ∈ Set.Icc (0 : ℝ) n, ‖f' t‖ ≤ C) :
    ‖∑ j ∈ range n, f j - ∫ t in (0 : ℝ)..n, f t‖ ≤ n * C := by
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
    (a := fun k : ℕ => (k : ℝ)) (n := n) (fun k _ => hcont.intervalIntegrable _ _)
  simp only [Nat.cast_zero] at hsplit
  rw [← hsplit, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j ∈ range n, ‖f j - ∫ t in (j : ℝ)..((j + 1 : ℕ) : ℝ), f t‖ ≤ C := by
    intro j hj
    have hj' := mem_range.mp hj
    have := norm_sub_integral_le (f := f) (f' := f') (C := C) (j : ℝ) hf fun t ht => hb t
      ⟨by linarith [ht.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)], by
        have : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj'
        linarith [ht.2]⟩
    simpa using this
  refine (sum_le_sum this).trans ?_
  simp

/-! ### The weight `φ(u) = ψ(u/X) e(βu²)` -/

/-- `φ(u) = ψ(u/X) e(βu²)`. -/
noncomputable def φw (Xr β u : ℝ) : ℂ := (ψ (u / Xr) : ℂ) * e (β * u ^ 2)

/-- Its derivative. -/
noncomputable def φw' (Xr β u : ℝ) : ℂ :=
  ((2 * Real.sin (Real.pi * (u / Xr)) * Real.cos (Real.pi * (u / Xr)) * (Real.pi / Xr) : ℝ) :
    ℂ) * e (β * u ^ 2) +
  (ψ (u / Xr) : ℂ) * (e (β * u ^ 2) * (2 * Real.pi * Complex.I * (β * (2 * u))))

theorem hasDerivAt_φw (Xr β u : ℝ) : HasDerivAt (φw Xr β) (φw' Xr β u) u := by
  have h1 : HasDerivAt (fun v => Real.sin (Real.pi * (v / Xr)))
      (Real.cos (Real.pi * (u / Xr)) * (Real.pi / Xr)) u := by
    have := (((hasDerivAt_id' u).div_const Xr).const_mul Real.pi).sin
    convert this using 1
    ring
  have h2 : HasDerivAt (fun v => ((ψ (v / Xr) : ℝ) : ℂ))
      (((2 * Real.sin (Real.pi * (u / Xr)) * Real.cos (Real.pi * (u / Xr)) *
        (Real.pi / Xr)) : ℝ) : ℂ) u := by
    have := (h1.fun_pow 2).ofReal_comp
    unfold ψ
    convert this using 1
    push_cast
    ring
  have h3 : HasDerivAt (fun v : ℝ => β * v ^ 2) (β * (2 * u)) u := by
    simpa using ((hasDerivAt_id' u).fun_pow 2).const_mul β
  have h4 := h2.mul (hasDerivAt_e_comp h3)
  unfold φw φw'
  convert h4 using 1
  push_cast
  ring

theorem norm_φw'_le {Xr : ℝ} (hX : 0 < Xr) (β u : ℝ) :
    ‖φw' Xr β u‖ ≤ Real.pi / Xr + 4 * Real.pi * |β| * |u| := by
  have hpi := Real.pi_pos
  unfold φw'
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(((2 * Real.sin (Real.pi * (u / Xr)) * Real.cos (Real.pi * (u / Xr)) *
      (Real.pi / Xr)) : ℝ) : ℂ) * e (β * u ^ 2)‖ ≤ Real.pi / Xr := by
    rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have h2s : 2 * Real.sin (Real.pi * (u / Xr)) * Real.cos (Real.pi * (u / Xr)) =
        Real.sin (2 * (Real.pi * (u / Xr))) := by rw [Real.sin_two_mul]
    rw [h2s, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / Xr)]
    have := Real.abs_sin_le_one (2 * (Real.pi * (u / Xr)))
    nlinarith [show 0 < Real.pi / Xr by positivity]
  have h2 : ‖(ψ (u / Xr) : ℂ) * (e (β * u ^ 2) * (2 * Real.pi * Complex.I * (β * (2 * u))))‖ ≤
      4 * Real.pi * |β| * |u| := by
    rw [norm_mul, norm_mul, norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (ψ_nonneg _)]
    have hn : ‖(2 * Real.pi * Complex.I * (β * (2 * u)) : ℂ)‖ = 4 * Real.pi * |β| * |u| := by
      have : (2 * Real.pi * Complex.I * (β * (2 * u)) : ℂ) =
          ((4 * Real.pi * β * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_mul, abs_of_pos hpi]
      norm_num
    rw [hn]
    have := ψ_le_one (u / Xr)
    have h0 : 0 ≤ 4 * Real.pi * |β| * |u| := by positivity
    nlinarith [ψ_nonneg (u / Xr)]
  linarith

/-- `ψ(u/X) ≤ (π u/X)²`. -/
theorem ψ_le_sq (Xr u : ℝ) : ψ (u / Xr) ≤ (Real.pi * (u / Xr)) ^ 2 := by
  unfold ψ
  have := Real.abs_sin_le_abs (x := Real.pi * (u / Xr))
  have h := pow_le_pow_left₀ (abs_nonneg _) this 2
  rwa [sq_abs, sq_abs] at h

/-- `ψ(u/X) ≤ (π (u - X)/X)²`. -/
theorem ψ_le_sq' {Xr : ℝ} (hX : Xr ≠ 0) (u : ℝ) :
    ψ (u / Xr) ≤ (Real.pi * ((u - Xr) / Xr)) ^ 2 := by
  unfold ψ
  have hshift : Real.sin (Real.pi * (u / Xr)) = -Real.sin (Real.pi * ((u - Xr) / Xr)) := by
    rw [show Real.pi * (u / Xr) = Real.pi * ((u - Xr) / Xr) + Real.pi by field_simp; ring,
      Real.sin_add_pi]
  rw [hshift, neg_sq]
  have := Real.abs_sin_le_abs (x := Real.pi * ((u - Xr) / Xr))
  have h := pow_le_pow_left₀ (abs_nonneg _) this 2
  rwa [sq_abs, sq_abs] at h

/-- The integral of `φ` near the ends of `[0, X]`. -/
theorem norm_integral_φw_le {Xr β c d : ℝ} (hcd : c ≤ d) (B : ℝ)
    (hB : ∀ u ∈ Set.Icc c d, ψ (u / Xr) ≤ B) :
    ‖∫ u in c..d, φw Xr β u‖ ≤ B * (d - c) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d) (C := B)
    (f := φw Xr β) fun u hu => by
      rw [Set.uIoc_of_le hcd] at hu
      unfold φw
      rw [norm_ψ_e]
      exact hB u ⟨hu.1.le, hu.2⟩
  rwa [abs_of_nonneg (by linarith)] at h

/-- `∫_0^X φ = X F(βX²)`. -/
theorem integral_φw {Xr : ℝ} (hX : 0 < Xr) (β : ℝ) :
    ∫ u in (0 : ℝ)..Xr, φw Xr β u = (Xr : ℂ) * Fk (β * Xr ^ 2) := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) (φw Xr β) hX.ne'
  simp only [mul_zero, mul_one] at h
  have h2 : ∫ u in (0 : ℝ)..Xr, φw Xr β u = (Xr : ℂ) * ∫ s in (0 : ℝ)..1, φw Xr β (Xr * s) := by
    rw [h, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hX.ne',
      Complex.ofReal_one, one_mul]
  rw [h2]
  congr 1
  unfold Fk
  refine intervalIntegral.integral_congr fun s _ => ?_
  unfold φw
  rw [mul_div_cancel_left₀ s hX.ne']
  congr 2
  ring

/-! ### The residue classes -/

/-- `∑_{1 ≤ b ≤ q} g(b) = ∑_{0 ≤ y < q} g(y)` when `g(q) = g(0)`. -/
theorem sum_Icc_one_eq_sum_range (q : ℕ) (g : ℕ → ℂ) (hg : g q = g 0) :
    ∑ b ∈ Icc 1 q, g b = ∑ y ∈ range q, g y := by
  have h1 : ∑ b ∈ Icc 1 q, g b = ∑ k ∈ range q, g (k + 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [add_tsub_cancel_right]
    exact sum_congr rfl fun k _ => by rw [add_comm]
  have h2 := Finset.sum_range_succ' g q
  have h3 := Finset.sum_range_succ g q
  rw [hg] at h3
  rw [h1]
  exact add_right_cancel (h2.symm.trans h3)

/-- The class decomposition `∑_{m ≤ M} F(m) = ∑_{b=1}^{q} ∑_{j ≤ (M-b)/q} F(b + qj)`. -/
theorem sum_Icc_classes (M q : ℕ) (hq : 0 < q) (hqM : q ≤ M) (F : ℕ → ℂ) :
    ∑ m ∈ Icc 1 M, F m = ∑ b ∈ Icc 1 q, ∑ j ∈ range ((M - b) / q + 1), F (b + q * j) := by
  rw [← sum_fiberwise_of_maps_to (s := Icc 1 M) (t := Icc 1 q)
    (g := fun m => (m - 1) % q + 1) ?_ F]
  · refine sum_congr rfl fun b hb => ?_
    have hb' := mem_Icc.mp hb
    rw [← sum_image (s := range ((M - b) / q + 1)) (g := fun j => b + q * j) (f := F)
      (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hq (by simpa using h))]
    congr 1
    ext m
    simp only [mem_filter, mem_Icc, mem_image, mem_range]
    constructor
    · rintro ⟨⟨hm1, hmM⟩, hmb⟩
      have hdm := Nat.div_add_mod (m - 1) q
      refine ⟨(m - 1) / q, ?_, ?_⟩
      · have hle : (m - 1) / q * q ≤ M - b := by
          rw [mul_comm]
          omega
        have := (Nat.le_div_iff_mul_le hq).mpr hle
        omega
      · omega
    · rintro ⟨j, hj, rfl⟩
      have hjle : j ≤ (M - b) / q := by omega
      have h1 : q * j ≤ M - b :=
        (Nat.mul_le_mul_left q hjle).trans (Nat.mul_div_le (M - b) q)
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · generalize q * j = P at *
        omega
      have : b + q * j - 1 = (b - 1) + q * j := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
  · intro m hm
    have hm' := mem_Icc.mp hm
    simp only [mem_Icc]
    have := Nat.mod_lt (m - 1) hq
    omega

theorem sqrt_le_X (N : ℕ) : ((Nat.sqrt N : ℕ) : ℝ) ≤ X N := by
  unfold X
  rw [Real.le_sqrt (by positivity) (by positivity)]
  exact_mod_cast Nat.sqrt_le' N

theorem X_lt_sqrt_add_one (N : ℕ) : X N < (Nat.sqrt N : ℝ) + 1 := by
  unfold X
  rw [Real.sqrt_lt' (by positivity)]
  exact_mod_cast Nat.lt_succ_sqrt' N

/-- One residue class against the integral. -/
theorem norm_class_sub_le {Xr β : ℝ} (hX : 0 < Xr) (M q b : ℕ) (hq : 0 < q) (hb1 : 1 ≤ b)
    (hbq : b ≤ q) (hqM : q ≤ M) (hMX : (M : ℝ) ≤ Xr) (hXM : Xr < M + 1) :
    ‖∑ j ∈ range ((M - b) / q + 1), φw Xr β ((b : ℝ) + q * (j : ℝ)) -
        (1 / (q : ℂ)) * ∫ u in (0 : ℝ)..Xr, φw Xr β u‖ ≤
      (Xr + q) * (Real.pi / Xr + 4 * Real.pi * |β| * (Xr + q)) +
        2 * Real.pi ^ 2 * q ^ 2 / Xr ^ 2 := by
  have hpi := Real.pi_pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  set J := (M - b) / q + 1 with hJ
  -- the class ends at `B' = b + qJ ∈ (X, X + q]`
  have hqJ1 : q * (J - 1) ≤ M - b := by
    rw [hJ, Nat.add_sub_cancel]
    exact Nat.mul_div_le (M - b) q
  have hqJ2 : M - b < q * J := by
    rw [hJ, mul_add, mul_one]
    have := Nat.lt_div_mul_add (a := M - b) hq
    linarith [mul_comm q ((M - b) / q)]
  have hJpos : 1 ≤ J := by rw [hJ]; exact Nat.le_add_left 1 _
  have hB'lo : Xr < (b : ℝ) + q * J := by
    have : M + 1 ≤ b + q * J := by omega
    have : ((M : ℝ) + 1) ≤ (b : ℝ) + q * J := by exact_mod_cast this
    linarith
  have hB'hi : (b : ℝ) + q * J ≤ Xr + q := by
    have h1 : b + q * J ≤ M + q := by
      have : q * J = q * (J - 1) + q := by
        rw [Nat.mul_sub, mul_one]
        have : q ≤ q * J := Nat.le_mul_of_pos_right q hJpos
        omega
      omega
    have : ((b : ℝ) + q * J) ≤ (M : ℝ) + q := by exact_mod_cast h1
    linarith
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hbqR : (b : ℝ) ≤ q := by exact_mod_cast hbq
  -- the class function
  set f : ℝ → ℂ := fun t => φw Xr β ((b : ℝ) + q * t) with hf_def
  have hf : ∀ t, HasDerivAt f (((q : ℝ) : ℂ) * φw' Xr β ((b : ℝ) + q * t)) t := by
    intro t
    have hin : HasDerivAt (fun t : ℝ => (b : ℝ) + q * t) (q : ℝ) t := by
      simpa using ((hasDerivAt_id' t).const_mul (q : ℝ)).const_add (b : ℝ)
    have := (hasDerivAt_φw Xr β ((b : ℝ) + q * t)).scomp t hin
    rw [Complex.real_smul] at this
    exact this
  set K := Real.pi / Xr + 4 * Real.pi * |β| * (Xr + q) with hK
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) J, ‖((q : ℝ) : ℂ) * φw' Xr β ((b : ℝ) + q * t)‖ ≤
      q * K := by
    intro t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hqR]
    apply mul_le_mul_of_nonneg_left _ hqR.le
    refine (norm_φw'_le hX β _).trans ?_
    have hu0 : 0 ≤ (b : ℝ) + q * t := by nlinarith [ht.1]
    have hu1 : (b : ℝ) + q * t ≤ Xr + q := by
      have : (q : ℝ) * t ≤ q * J := mul_le_mul_of_nonneg_left ht.2 hqR.le
      linarith
    rw [abs_of_nonneg hu0, hK]
    have : 4 * Real.pi * |β| * ((b : ℝ) + q * t) ≤ 4 * Real.pi * |β| * (Xr + q) :=
      mul_le_mul_of_nonneg_left hu1 (by positivity)
    linarith
  have hsum := norm_sum_sub_integral_le (f := f) J hf hbound
  -- `∫_0^J f = (1/q) ∫_b^{b+qJ} φ`
  have hsub : ∫ t in (0 : ℝ)..J, f t =
      (1 / (q : ℂ)) * ∫ u in (b : ℝ)..(b : ℝ) + q * J, φw Xr β u := by
    have := intervalIntegral.integral_comp_add_mul (a := 0) (b := (J : ℝ)) (φw Xr β)
      hqR.ne' (b : ℝ)
    simp only [mul_zero, add_zero] at this
    rw [hf_def, this, Complex.real_smul]
    push_cast
    ring
  -- the two ends
  have hcont : Continuous (φw Xr β) := continuous_iff_continuousAt.2 fun u =>
    (hasDerivAt_φw Xr β u).continuousAt
  have hii : ∀ c d : ℝ, IntervalIntegrable (φw Xr β) volume c d :=
    fun c d => hcont.intervalIntegrable c d
  have hends : (∫ u in (b : ℝ)..(b : ℝ) + q * J, φw Xr β u) - ∫ u in (0 : ℝ)..Xr, φw Xr β u =
      (∫ u in Xr..(b : ℝ) + q * J, φw Xr β u) - ∫ u in (0 : ℝ)..(b : ℝ), φw Xr β u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 b) (hii b Xr),
      ← intervalIntegral.integral_add_adjacent_intervals (hii b Xr) (hii Xr _)]
    ring
  have hend1 : ‖∫ u in (0 : ℝ)..(b : ℝ), φw Xr β u‖ ≤ (Real.pi * (q / Xr)) ^ 2 * q := by
    have := norm_integral_φw_le (Xr := Xr) (β := β) (c := 0) (d := b) (by linarith)
      ((Real.pi * (q / Xr)) ^ 2) fun u hu => by
        refine (ψ_le_sq Xr u).trans ?_
        have h0 : 0 ≤ Real.pi * (u / Xr) := by
          have : 0 ≤ u / Xr := div_nonneg hu.1 hX.le
          positivity
        apply pow_le_pow_left₀ h0
        apply mul_le_mul_of_nonneg_left _ hpi.le
        exact div_le_div_of_nonneg_right (hu.2.trans hbqR) hX.le
    refine this.trans ?_
    apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hend2 : ‖∫ u in Xr..(b : ℝ) + q * J, φw Xr β u‖ ≤ (Real.pi * (q / Xr)) ^ 2 * q := by
    have := norm_integral_φw_le (Xr := Xr) (β := β) (c := Xr) (d := (b : ℝ) + q * J)
      hB'lo.le ((Real.pi * (q / Xr)) ^ 2) fun u hu => by
        refine (ψ_le_sq' hX.ne' u).trans ?_
        have h0 : 0 ≤ Real.pi * ((u - Xr) / Xr) := by
          have : 0 ≤ (u - Xr) / Xr := div_nonneg (by linarith [hu.1]) hX.le
          positivity
        apply pow_le_pow_left₀ h0
        apply mul_le_mul_of_nonneg_left _ hpi.le
        exact div_le_div_of_nonneg_right (by linarith [hu.2]) hX.le
    refine this.trans ?_
    apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- assemble
  have hdecomp : ∑ j ∈ range J, φw Xr β ((b : ℝ) + q * (j : ℝ)) -
      (1 / (q : ℂ)) * ∫ u in (0 : ℝ)..Xr, φw Xr β u =
      (∑ j ∈ range J, f j - ∫ t in (0 : ℝ)..J, f t) +
        (1 / (q : ℂ)) * ((∫ u in Xr..(b : ℝ) + q * J, φw Xr β u) -
          ∫ u in (0 : ℝ)..(b : ℝ), φw Xr β u) := by
    rw [hsub, ← hends]
    ring
  rw [hdecomp]
  refine (norm_add_le _ _).trans ?_
  have hq1 : ‖(1 / (q : ℂ))‖ = 1 / q := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [norm_mul, hq1]
  have hJq : (J : ℝ) * q ≤ Xr + q := by
    have := hB'hi
    nlinarith
  have hK0 : 0 ≤ K := by positivity
  calc _ ≤ (J : ℝ) * (q * K) + 1 / q * ((Real.pi * (q / Xr)) ^ 2 * q +
        (Real.pi * (q / Xr)) ^ 2 * q) := by
        gcongr
        exact (norm_sub_le _ _).trans (by linarith)
    _ = (J : ℝ) * q * K + 2 * Real.pi ^ 2 * q ^ 2 / Xr ^ 2 := by
        field_simp
        ring
    _ ≤ (Xr + q) * K + 2 * Real.pi ^ 2 * q ^ 2 / Xr ^ 2 := by
        gcongr

/-- **`T` near `a/q`.** For `1 ≤ q ≤ ⌊√N⌋`:
`‖T(a/q + β) − (G(a,q)/q) X F(βN)‖ ≤ q((X+q)(π/X + 4π|β|(X+q)) + 2π²q²/X²)`. -/
theorem norm_T_sub_main_le (N : ℕ) (hN : 0 < N) (q : ℕ) (hq : 0 < q) (hqM : q ≤ Nat.sqrt N)
    (a : ℤ) (β : ℝ) :
    ‖T N ((a : ℝ) / q + β) - Gz a q / q * ((X N : ℂ) * Fk (β * N))‖ ≤
      q * ((X N + q) * (Real.pi / X N + 4 * Real.pi * |β| * (X N + q)) +
        2 * Real.pi ^ 2 * q ^ 2 / X N ^ 2) := by
  have hX : 0 < X N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hXsq : X N ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg N)
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  -- `T` as a sum over residue classes
  have hT : T N ((a : ℝ) / q + β) = ∑ b ∈ Icc 1 q, e (((a * (b : ℤ) ^ 2 : ℤ) : ℝ) / q) *
      ∑ j ∈ range ((Nat.sqrt N - b) / q + 1), φw (X N) β ((b : ℝ) + q * (j : ℝ)) := by
    unfold T
    rw [sum_Icc_classes (Nat.sqrt N) q hq hqM]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hper : e (((a * (((b + q * j : ℕ) : ℤ)) ^ 2 : ℤ) : ℝ) / q) =
        e (((a * (b : ℤ) ^ 2 : ℤ) : ℝ) / q) :=
      e_div_congr q hq ⟨a * (2 * b * j + q * j ^ 2), by push_cast; ring⟩
    rw [← hper]
    unfold φw
    have hsplit : ((((b + q * j : ℕ)) : ℝ)) ^ 2 * ((a : ℝ) / q + β) =
        ((a * (((b + q * j : ℕ) : ℤ)) ^ 2 : ℤ) : ℝ) / q + β * ((b : ℝ) + q * (j : ℝ)) ^ 2 := by
      push_cast
      field_simp
    rw [hsplit, e_add]
    push_cast
    ring
  -- the main term as a sum over residue classes
  have hG : ∑ b ∈ Icc 1 q, e (((a * (b : ℤ) ^ 2 : ℤ) : ℝ) / q) = Gz a q := by
    unfold Gz
    refine sum_Icc_one_eq_sum_range q (fun b => e (((a * (b : ℤ) ^ 2 : ℤ) : ℝ) / q)) ?_
    exact e_div_congr q hq ⟨a * q, by push_cast; ring⟩
  have hmain : Gz a q / q * ((X N : ℂ) * Fk (β * N)) =
      ∑ b ∈ Icc 1 q, e (((a * (b : ℤ) ^ 2 : ℤ) : ℝ) / q) *
        ((1 / (q : ℂ)) * ∫ u in (0 : ℝ)..X N, φw (X N) β u) := by
    rw [← sum_mul, hG, integral_φw hX, hXsq]
    ring
  rw [hT, hmain, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (norm_sum_le _ _).trans ?_
  have hclass : ∀ b ∈ Icc 1 q, ‖e (((a * (b : ℤ) ^ 2 : ℤ) : ℝ) / q) *
      (∑ j ∈ range ((Nat.sqrt N - b) / q + 1), φw (X N) β ((b : ℝ) + q * (j : ℝ)) -
        (1 / (q : ℂ)) * ∫ u in (0 : ℝ)..X N, φw (X N) β u)‖ ≤
      (X N + q) * (Real.pi / X N + 4 * Real.pi * |β| * (X N + q)) +
        2 * Real.pi ^ 2 * q ^ 2 / X N ^ 2 := by
    intro b hb
    have hb' := mem_Icc.mp hb
    rw [norm_mul, norm_e, one_mul]
    exact norm_class_sub_le hX (Nat.sqrt N) q b hq hb'.1 hb'.2 hqM (sqrt_le_X N)
      (X_lt_sqrt_add_one N)
  refine (sum_le_sum hclass).trans ?_
  simp only [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
  exact le_of_eq (by ring)

end TwoPrimesSquare
