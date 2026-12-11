module

public import TwoPrimesSquare.CircleMethod.Parseval
public import TwoPrimesSquare.CircleMethod.PrimeMass

/-!
# Summation by parts over the arcs (minor-arc steps 3 and 4)

Let `r₀ = r_0 ≤ r_1 ≤ … ≤ r_K` and write `𝔐_k = 𝔐_{δ₀, r_k} ∩ (0, 1]`. These sets increase
with `k`, and `𝔪 = (0, 1] \ 𝔐_0` is the minor arc set. Suppose that

* (sup bound) `‖T(α)‖ ≤ g_k` for `α ∈ (0, 1] \ 𝔐_k`, with `g_0 ≥ g_1 ≥ … ≥ g_K ≥ 0`;
* (large sieve) `∫_{𝔐_k} |S|² ≤ H_k Σ` for `1 ≤ k ≤ K`, where `Σ = ∫_0^1 |S|²`.

Then `‖∫_𝔪 F‖ ≤ Σ (g_K + ∑_{k=1}^{K} H_k (g_{k-1} - g_k))`.

This is a discrete form of Helfgott's summation by parts (*The ternary Goldbach problem*,
Prop. 13.1.2): `𝔪` splits into the shells `𝔐_{k+1} \ 𝔐_k`, where `‖T‖ ≤ g_k`, and the
complement of `𝔐_K`, where `‖T‖ ≤ g_K`; then Abel summation turns the shell masses into the
large-sieve bounds.

`norm_Imin_le_of_sup_bound` combines this with Helfgott's large sieve
(`HelfgottLargeSieveStatement`), with Parseval, and with the prime-mass bound. What is left
for `minor_arc_estimate` is the sup bound for `T` and the choice of `r_k`, `g_k` with the
resulting numerical inequality.

Everything in this file is proved.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TwoPrimesSquare

open Finset MeasureTheory

@[fun_prop]
theorem continuous_S (N : ℕ) : Continuous (S N) := by
  unfold S
  fun_prop

@[fun_prop]
theorem continuous_T (N : ℕ) : Continuous (T N) := by
  unfold T
  fun_prop

/-- Helfgott's arcs grow with `r`. -/
theorem majorArcs_mono {δ y r r' : ℝ} (hδ : 0 ≤ δ) (hy : 0 < y) (hr : r ≤ r') :
    majorArcs δ r y ⊆ majorArcs δ r' y := by
  rintro α ⟨q, a, hq, hga, h⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨q, a, hq, hga, ?_⟩
  rcases h with ⟨ho, hqr, hα⟩ | ⟨he, hqr, hα⟩
  · refine Or.inl ⟨ho, hqr.trans hr, hα.trans ?_⟩
    gcongr
  · refine Or.inr ⟨he, hqr.trans (by linarith), hα.trans ?_⟩
    gcongr

/-- The mass `∫_{𝔐_{δ₀,r} ∩ (0,1]} |S|²` of the arcs of level `r`. -/
noncomputable def arcMass (N : ℕ) (r : ℝ) : ℝ :=
  ∫ α in majorArcs δ₀ r (x N) ∩ Set.Ioc 0 1, ‖S N α‖ ^ 2

theorem integrableOn_of_subset {f : ℝ → ℝ} (hf : Continuous f) {E : Set ℝ}
    (hE : E ⊆ Set.Ioc 0 1) : IntegrableOn f E :=
  (hf.integrableOn_Ioc (a := 0) (b := 1)).mono_set hE

/-- **The shells.** With `h = |S|² ‖T‖`, peeling off `𝔐_{k+1} \ 𝔐_k` one level at a time:
`∫_{(0,1] \ 𝔐_0} h ≤ ∑_{k < K} g_k (μ_{k+1} - μ_k) + ∫_{(0,1] \ 𝔐_K} h`. -/
theorem integral_shells (N : ℕ) (hN : 0 < N) (r g : ℕ → ℝ) (hr : ∀ k, r k ≤ r (k + 1))
    (K : ℕ)
    (hsup : ∀ k < K, ∀ α ∈ Set.Ioc (0 : ℝ) 1 \ majorArcs δ₀ (r k) (x N), ‖T N α‖ ≤ g k) :
    ∫ α in Set.Ioc 0 1 \ majorArcs δ₀ (r 0) (x N), ‖S N α‖ ^ 2 * ‖T N α‖ ≤
      ∑ k ∈ range K, g k * (arcMass N (r (k + 1)) - arcMass N (r k)) +
        ∫ α in Set.Ioc 0 1 \ majorArcs δ₀ (r K) (x N), ‖S N α‖ ^ 2 * ‖T N α‖ := by
  have hx := x_pos hN
  have hδ : (0 : ℝ) ≤ δ₀ := by unfold δ₀; norm_num
  have hcont1 : Continuous fun α => ‖S N α‖ ^ 2 := by fun_prop
  have hcont2 : Continuous fun α => ‖S N α‖ ^ 2 * ‖T N α‖ := by fun_prop
  induction K with
  | zero => simp
  | succ K ih =>
    refine (ih fun k hk => hsup k (by omega)).trans ?_
    rw [sum_range_succ, add_assoc]
    gcongr
    set MK := majorArcs δ₀ (r K) (x N)
    set MK1 := majorArcs δ₀ (r (K + 1)) (x N)
    have hsub : MK ⊆ MK1 := majorArcs_mono hδ hx (hr K)
    have hmK1 : MeasurableSet MK1 := measurableSet_majorArcs _ _ _
    have hmK : MeasurableSet MK := measurableSet_majorArcs _ _ _
    -- split `(0,1] \ 𝔐_K` along `𝔐_{K+1}`
    have hsplit := integral_inter_add_sdiff (μ := volume)
      (f := fun α => ‖S N α‖ ^ 2 * ‖T N α‖) hmK1
      (integrableOn_of_subset hcont2 (E := Set.Ioc 0 1 \ MK) Set.sdiff_subset)
    have hdiff : (Set.Ioc (0 : ℝ) 1 \ MK) \ MK1 = Set.Ioc 0 1 \ MK1 := by
      ext α
      simp only [Set.mem_sdiff]
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, fun h => h3 (hsub h)⟩, h3⟩
    rw [hdiff] at hsplit
    rw [← hsplit]
    gcongr
    -- the shell: `‖T‖ ≤ g_K` there, and its `|S|²`-mass is `μ_{K+1} - μ_K`
    have hshell_sub : (Set.Ioc (0 : ℝ) 1 \ MK) ∩ MK1 ⊆ Set.Ioc 0 1 :=
      fun α h => h.1.1
    have hmshell : MeasurableSet ((Set.Ioc (0 : ℝ) 1 \ MK) ∩ MK1) :=
      (measurableSet_Ioc.diff hmK).inter hmK1
    calc ∫ α in (Set.Ioc 0 1 \ MK) ∩ MK1, ‖S N α‖ ^ 2 * ‖T N α‖
        ≤ ∫ α in (Set.Ioc 0 1 \ MK) ∩ MK1, g K * ‖S N α‖ ^ 2 := by
          refine setIntegral_mono_on (integrableOn_of_subset hcont2 hshell_sub)
            (integrableOn_of_subset (hcont1.const_mul (g K)) hshell_sub) hmshell
            fun α hα => ?_
          rw [mul_comm (g K)]
          exact mul_le_mul_of_nonneg_left (hsup K (by omega) α hα.1) (sq_nonneg _)
      _ = g K * (arcMass N (r (K + 1)) - arcMass N (r K)) := by
          rw [integral_const_mul]
          congr 1
          have h2 := integral_inter_add_sdiff (μ := volume) (f := fun α => ‖S N α‖ ^ 2) hmK
            (integrableOn_of_subset hcont1 (E := MK1 ∩ Set.Ioc 0 1) Set.inter_subset_right)
          have e1 : (MK1 ∩ Set.Ioc (0 : ℝ) 1) ∩ MK = MK ∩ Set.Ioc 0 1 := by
            ext α
            simp only [Set.mem_inter_iff]
            constructor
            · rintro ⟨⟨-, h2⟩, h3⟩
              exact ⟨h3, h2⟩
            · rintro ⟨h3, h2⟩
              exact ⟨⟨hsub h3, h2⟩, h3⟩
          have e2 : (MK1 ∩ Set.Ioc (0 : ℝ) 1) \ MK = (Set.Ioc 0 1 \ MK) ∩ MK1 := by
            ext α
            simp only [Set.mem_inter_iff, Set.mem_sdiff]
            tauto
          rw [e1, e2] at h2
          unfold arcMass
          linarith

/-- **Abel summation** for the shell masses. -/
theorem abel_shells (K : ℕ) (g μ : ℕ → ℝ) (mass : ℝ) :
    ∑ k ∈ range K, g k * (μ (k + 1) - μ k) + g K * (mass - μ K) =
      g K * mass - g 0 * μ 0 + ∑ k ∈ range K, (g k - g (k + 1)) * μ (k + 1) := by
  induction K with
  | zero => simp; ring
  | succ K ih =>
    rw [sum_range_succ, sum_range_succ]
    linear_combination ih

theorem sum_mul_comm_aux (K : ℕ) (g H : ℕ → ℝ) (c : ℝ) :
    ∑ k ∈ range K, (g k - g (k + 1)) * (H (k + 1) * c) =
      c * ∑ k ∈ range K, H (k + 1) * (g k - g (k + 1)) := by
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by ring

/-- **Summation by parts over the arcs.** -/
theorem norm_Imin_le_of_shells (N : ℕ) (hN : 0 < N) (K : ℕ) (r g H : ℕ → ℝ)
    (hr0 : r 0 = r₀) (hr : ∀ k, r k ≤ r (k + 1))
    (hg0 : ∀ k, 0 ≤ g k) (hg : ∀ k, g (k + 1) ≤ g k)
    (hsup : ∀ k ≤ K, ∀ α ∈ Set.Ioc (0 : ℝ) 1 \ majorArcs δ₀ (r k) (x N), ‖T N α‖ ≤ g k)
    (hsieve : ∀ k < K, arcMass N (r (k + 1)) ≤ H (k + 1) * ∑ p ∈ P N, w N p ^ 2) :
    ‖Imin N‖ ≤ (∑ p ∈ P N, w N p ^ 2) *
      (g K + ∑ k ∈ range K, H (k + 1) * (g k - g (k + 1))) := by
  set mass := ∑ p ∈ P N, w N p ^ 2
  have hcont1 : Continuous fun α => ‖S N α‖ ^ 2 := by fun_prop
  have hcont2 : Continuous fun α => ‖S N α‖ ^ 2 * ‖T N α‖ := by fun_prop
  have hx := x_pos hN
  -- `‖∫_𝔪 F‖ ≤ ∫_𝔪 |S|² ‖T‖`
  have h1 : ‖Imin N‖ ≤ ∫ α in Set.Ioc 0 1 \ majorArcs δ₀ (r 0) (x N), ‖S N α‖ ^ 2 * ‖T N α‖ := by
    unfold Imin minor
    rw [hr0]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine setIntegral_congr_fun ((measurableSet_Ioc).diff (measurableSet_majorArcs _ _ _))
      fun α _ => ?_
    unfold F
    rw [norm_mul, norm_mul, norm_pow, norm_e, mul_one]
  -- the outer region
  have hM : MeasurableSet (majorArcs δ₀ (r K) (x N)) := measurableSet_majorArcs _ _ _
  have hout : ∫ α in Set.Ioc 0 1 \ majorArcs δ₀ (r K) (x N), ‖S N α‖ ^ 2 * ‖T N α‖ ≤
      g K * (mass - arcMass N (r K)) := by
    calc ∫ α in Set.Ioc 0 1 \ majorArcs δ₀ (r K) (x N), ‖S N α‖ ^ 2 * ‖T N α‖
        ≤ ∫ α in Set.Ioc 0 1 \ majorArcs δ₀ (r K) (x N), g K * ‖S N α‖ ^ 2 := by
          refine setIntegral_mono_on (integrableOn_of_subset hcont2 Set.sdiff_subset)
            (integrableOn_of_subset (hcont1.const_mul (g K)) Set.sdiff_subset)
            (measurableSet_Ioc.diff hM) fun α hα => ?_
          rw [mul_comm (g K)]
          exact mul_le_mul_of_nonneg_left (hsup K le_rfl α hα) (sq_nonneg _)
      _ = g K * (mass - arcMass N (r K)) := by
          rw [integral_const_mul]
          congr 1
          have h2 := integral_inter_add_sdiff (μ := volume) (f := fun α => ‖S N α‖ ^ 2) hM
            (integrableOn_of_subset hcont1 (E := Set.Ioc 0 1) subset_rfl)
          rw [integral_norm_sq_S] at h2
          rw [Set.inter_comm] at h2
          unfold arcMass
          linarith
  have hshells := integral_shells N hN r g hr K fun k hk => hsup k hk.le
  have habel := abel_shells K g (fun k => arcMass N (r k)) mass
  have hμ0 : 0 ≤ arcMass N (r 0) :=
    setIntegral_nonneg ((measurableSet_majorArcs _ _ _).inter measurableSet_Ioc)
      fun α _ => sq_nonneg _
  have hmass0 : 0 ≤ mass := sum_nonneg fun p _ => sq_nonneg _
  have hterms : ∑ k ∈ range K, (g k - g (k + 1)) * arcMass N (r (k + 1)) ≤
      ∑ k ∈ range K, (g k - g (k + 1)) * (H (k + 1) * mass) := by
    refine sum_le_sum fun k hk => ?_
    exact mul_le_mul_of_nonneg_left (hsieve k (mem_range.mp hk)) (by linarith [hg k])
  have hfin := sum_mul_comm_aux K g H mass
  have hg0μ : 0 ≤ g 0 * arcMass N (r 0) := mul_nonneg (hg0 0) hμ0
  linarith

/-- The large-sieve ratio `(log 2r + 1.36)/(log 2Q + 1.3325)`, `Q = √(x/(2δ₀))`. -/
noncomputable def sieveRatio (N : ℕ) (r : ℝ) : ℝ :=
  (Real.log (2 * r) + 136 / 100) / (Real.log (2 * Real.sqrt (x N / (2 * δ₀))) + 13325 / 10000)

/-- The admissible levels for Helfgott's Corollary 12.2.5. -/
def SieveAdmissible (N : ℕ) (r : ℝ) : Prop :=
  10 ^ 5 ≤ r ∧ (20000 * r) ^ 2 ≤ x N / (2 * δ₀) ∧
    2 * r ≤ (2 * Real.sqrt (x N / (2 * δ₀))) ^ (3 / 5 : ℝ)

/-- **The large sieve applied to `S`.** -/
theorem arcMass_le (hLS : HelfgottLargeSieveStatement) (N : ℕ) {r : ℝ}
    (hr : SieveAdmissible N r) :
    arcMass N r ≤ sieveRatio N r * ∑ p ∈ P N, w N p ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := hr
  have hδ : (1 : ℝ) ≤ δ₀ := by unfold δ₀; norm_num
  have hprimes : ∀ n ∈ P N, n.Prime ∧ Real.sqrt (x N) < n := by
    intro n hn
    simp only [P, Finset.mem_filter] at hn
    exact hn.2
  have h := hLS (x N) δ₀ r (P N) (fun n => (w N n : ℂ)) h1 hδ h2 h3 hprimes
  have hnorm : ∑ n ∈ P N, ‖((w N n : ℝ) : ℂ)‖ ^ 2 = ∑ p ∈ P N, w N p ^ 2 := by
    refine sum_congr rfl fun n _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hnorm] at h
  exact h

/-- **The minor arcs, reduced to a sup bound for `T`.** Given levels
`r₀ = r_0 ≤ … ≤ r_K` that are admissible for the large sieve, and a bound `‖T‖ ≤ g_k` off
`𝔐_{δ₀,r_k}` with `g` nonincreasing and nonnegative,
`‖∫_𝔪 F‖ ≤ log(8N) log 4 (x√π/2) (g_K + ∑_{k=1}^{K} H(r_k)(g_{k-1} - g_k))`,
where `H` is the large-sieve ratio. -/
theorem norm_Imin_le_of_sup_bound (hLS : HelfgottLargeSieveStatement) (N : ℕ) (hN : 0 < N)
    (K : ℕ) (r g : ℕ → ℝ) (hr0 : r 0 = r₀) (hr : ∀ k, r k ≤ r (k + 1))
    (hg0 : ∀ k, 0 ≤ g k) (hg : ∀ k, g (k + 1) ≤ g k)
    (hsup : ∀ k ≤ K, ∀ α ∈ Set.Ioc (0 : ℝ) 1 \ majorArcs δ₀ (r k) (x N), ‖T N α‖ ≤ g k)
    (hadm : ∀ k, 1 ≤ k → k ≤ K → SieveAdmissible N (r k))
    (hH : ∀ k, 1 ≤ k → k ≤ K → 0 ≤ sieveRatio N (r k)) :
    ‖Imin N‖ ≤ Real.log (8 * N) * Real.log 4 * (x N * Real.sqrt Real.pi / 2) *
      (g K + ∑ k ∈ range K, sieveRatio N (r (k + 1)) * (g k - g (k + 1))) := by
  have hmain := norm_Imin_le_of_shells N hN K r g (fun k => sieveRatio N (r k)) hr0 hr hg0 hg
    hsup fun k hk => arcMass_le hLS N (hadm (k + 1) (by omega) (by omega))
  refine hmain.trans ?_
  have hbr : 0 ≤ g K + ∑ k ∈ range K, sieveRatio N (r (k + 1)) * (g k - g (k + 1)) := by
    refine add_nonneg (hg0 K) (sum_nonneg fun k hk => ?_)
    exact mul_nonneg (hH (k + 1) (by omega) (by have := mem_range.mp hk; omega))
      (by linarith [hg k])
  exact mul_le_mul_of_nonneg_right (sum_w_sq_le N hN) hbr

end TwoPrimesSquare
