module

public import TwoPrimesSquare.CircleMethod.MajorArc.Defs
public import TwoPrimesSquare.CircleMethod.Orthogonality
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The major arcs as a disjoint union of arcs

For `N ≥ 10^36`, `∫_{𝔐 ∩ (0,1]} F = ∑_{q, a} ∫_{-L_q}^{L_q} F(a/q + β) dβ`, the sum over the
moduli `q ∈ Qset` and the reduced residues `0 ≤ a < q` (`Imaj_eq_sum`).

* `F` and `𝔐_{δ₀,r₀}` are `1`-periodic, so `(0, 1]` can be replaced by `(-c, 1 - c]` with
  `c = 10^{-10}`.
* On `(-c, 1 - c]`, `𝔐_{δ₀,r₀}` is exactly the union of the arcs `|α − a/q| ≤ L_q` with
  `0 ≤ a < q`: the widths are below `10^{-29}`.
* The arcs are pairwise disjoint, because distinct reduced fractions with denominators
  `≤ 3·10^5` are at least `1/(9·10^{10})` apart.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TwoPrimesSquare

open Finset MeasureTheory

theorem e_natCast (n : ℕ) : e (n : ℝ) = 1 := by
  have := e_intCast (n : ℤ)
  rwa [Int.cast_natCast] at this

theorem S_add_one (N : ℕ) (α : ℝ) : S N (α + 1) = S N α := by
  unfold S
  refine sum_congr rfl fun p _ => ?_
  rw [show (p : ℝ) * (α + 1) = p * α + p by ring, e_add, e_natCast, mul_one]

theorem T_add_one (N : ℕ) (α : ℝ) : T N (α + 1) = T N α := by
  unfold T
  refine sum_congr rfl fun m _ => ?_
  rw [show (m : ℝ) ^ 2 * (α + 1) = m ^ 2 * α + ((m ^ 2 : ℕ) : ℝ) by push_cast; ring, e_add,
    e_natCast, mul_one]

theorem F_add_one (N : ℕ) (α : ℝ) : F N (α + 1) = F N α := by
  unfold F
  rw [S_add_one, T_add_one]
  have : e (-((N : ℝ) * (α + 1))) = e (-((N : ℝ) * α)) := by
    rw [show -((N : ℝ) * (α + 1)) = -((N : ℝ) * α) + ((-(N : ℤ) : ℤ) : ℝ) by push_cast; ring,
      e_add, e_intCast, mul_one]
  rw [this]

theorem mem_majorArcs_add_int {δ r y α : ℝ} (k : ℤ) (h : α ∈ majorArcs δ r y) :
    α + k ∈ majorArcs δ r y := by
  obtain ⟨q, a, hq, hcop, hcase⟩ := h
  refine ⟨q, a + k * q, hq, ?_, ?_⟩
  · rw [Int.gcd_add_mul_right_left]
    exact hcop
  · have hq' : (q : ℝ) ≠ 0 := by positivity
    have hid : α + k - (((a + k * q : ℤ) : ℝ)) / q = α - (a : ℝ) / q := by
      push_cast
      field_simp
      ring
    rw [hid]
    exact hcase

theorem periodic_indicator_F (N : ℕ) :
    Function.Periodic ((majorArcs δ₀ r₀ (x N)).indicator (F N)) 1 := by
  intro α
  by_cases h : α ∈ majorArcs δ₀ r₀ (x N)
  · have h1 : α + 1 ∈ majorArcs δ₀ r₀ (x N) := by
      have := mem_majorArcs_add_int (1 : ℤ) h
      simpa using this
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem h, F_add_one]
  · have h1 : α + 1 ∉ majorArcs δ₀ r₀ (x N) := by
      intro h1
      apply h
      have := mem_majorArcs_add_int (-1 : ℤ) h1
      simpa using this
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h]

/-- The arc around `a/q`. -/
noncomputable def arcSet (N : ℕ) (i : Σ _ : ℕ, ℕ) : Set ℝ :=
  Set.Icc ((i.2 : ℝ) / i.1 - Lq N i.1) ((i.2 : ℝ) / i.1 + Lq N i.1)

/-- The arc widths are tiny. -/
theorem Lq_le_tiny {N q : ℕ} (hN : 10 ^ 36 ≤ N) (hq : 1 ≤ q) : Lq N q ≤ 1 / 10 ^ 20 := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hx0 := x_pos hN0
  have hNR : (10 : ℝ) ^ 36 ≤ N := by exact_mod_cast hN
  have hx : (5 : ℝ) * 10 ^ 35 ≤ x N := by
    unfold x nu
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  refine (Lq_le hN0 hq).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

set_option linter.constructorNameAsVariable false in
theorem Imaj_eq_sum {N : ℕ} (hN : 10 ^ 36 ≤ N) :
    Imaj N = ∑ q ∈ Qset, ∑ a ∈ Res q,
      ∫ β in (-Lq N q)..(Lq N q), F N ((a : ℝ) / q + β) := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hx0 := x_pos hN0
  have hMm : MeasurableSet (majorArcs δ₀ r₀ (x N)) := measurableSet_majorArcs _ _ _
  set c : ℝ := 1 / 10 ^ 10 with hc
  -- step 1: shift the period
  have h1 : Imaj N = ∫ α in Set.Ioc (-c) (1 - c), (majorArcs δ₀ r₀ (x N)).indicator (F N) α := by
    unfold Imaj major
    rw [Set.inter_comm, ← setIntegral_indicator hMm,
      ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le (by norm_num : -c ≤ 1 - c)]
    have := (periodic_indicator_F N).intervalIntegral_add_eq 0 (-c)
    rw [zero_add, show -c + 1 = 1 - c by ring] at this
    exact this
  -- step 2: the arcs
  set I : Finset (Σ _ : ℕ, ℕ) := Qset.sigma Res with hI
  have hset : Set.Ioc (-c) (1 - c) ∩ majorArcs δ₀ r₀ (x N) = ⋃ i ∈ I, arcSet N i := by
    ext α
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_iUnion, exists_prop, arcSet,
      Set.mem_Icc, hI, mem_sigma]
    constructor
    · rintro ⟨⟨hα1, hα2⟩, q, a, hq, hcop, hcase⟩
      rw [hc] at hα1 hα2
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
      -- the modulus and the bound
      obtain ⟨hqQ, hL⟩ : q ∈ Qset ∧ |α - a / q| ≤ Lq N q := by
        rcases hcase with ⟨hodd, hqr, hb⟩ | ⟨heven, hqr, hb⟩
        · refine ⟨mem_union_left _ ?_, ?_⟩
          · simp only [Qo, mem_filter, mem_Icc]
            exact ⟨⟨hq, by exact_mod_cast hqr⟩, hodd⟩
          · unfold Lq; rw [ite_eq_left hodd]; exact hb
        · refine ⟨mem_union_right _ ?_, ?_⟩
          · simp only [Qe, mem_filter, mem_Icc]
            refine ⟨⟨hq, ?_⟩, heven⟩
            have : (q : ℝ) ≤ 2 * (r₀ : ℕ) := hqr
            exact_mod_cast this
          · unfold Lq; rw [ite_eq_right (Nat.not_odd_iff_even.mpr heven)]; exact hb
      obtain ⟨hq1, hq3⟩ := mem_Qset hqQ
      have hq3' : (q : ℝ) ≤ 300000 := by exact_mod_cast hq3
      have htiny := Lq_le_tiny hN hq1
      rw [abs_le] at hL
      -- `0 ≤ a < q`
      have ha0 : 0 ≤ a := by
        by_contra hneg
        replace hneg := not_le.mp hneg
        have : (a : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
        have h2 : (a : ℝ) / q ≤ -1 / q := div_le_div_of_nonneg_right this hq0.le
        have h3 : -1 / (q : ℝ) ≤ -1 / 300000 := by
          rw [div_le_div_iff₀ hq0 (by norm_num)]; linarith
        linarith [hL.1]
      have haq : a < q := by
        by_contra hge
        replace hge := not_lt.mp hge
        have : (q : ℝ) ≤ a := by exact_mod_cast hge
        have h2 : (1 : ℝ) ≤ a / q := by rw [le_div_iff₀ hq0]; linarith
        linarith [hL.2]
      refine ⟨⟨q, a.toNat⟩, ⟨hqQ, ?_⟩, ?_⟩
      · simp only [Res, mem_filter, mem_range]
        refine ⟨by omega, ?_⟩
        have h' : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha0
        rw [← h', Int.gcd_natCast_natCast] at hcop
        exact hcop
      · have h' : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
          have := Int.toNat_of_nonneg ha0
          exact_mod_cast this
        simp only
        rw [h']
        constructor <;> linarith [hL.1, hL.2]
    · rintro ⟨⟨q, a⟩, ⟨hqQ, haR⟩, hα1, hα2⟩
      simp only at hα1 hα2 haR hqQ
      obtain ⟨hq1, hq3⟩ := mem_Qset hqQ
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
      have hq3' : (q : ℝ) ≤ 300000 := by exact_mod_cast hq3
      have htiny := Lq_le_tiny hN hq1
      simp only [Res, mem_filter, mem_range] at haR
      obtain ⟨haq, hcop⟩ := haR
      have ha0 : (0 : ℝ) ≤ a / q := by positivity
      have haq' : (a : ℝ) / q ≤ 1 - 1 / 300000 := by
        have h1 : (a : ℝ) + 1 ≤ q := by exact_mod_cast haq
        rw [div_le_iff₀ hq0]
        have : (q : ℝ) / 300000 ≤ 1 := by rw [div_le_one (by norm_num)]; exact hq3'
        nlinarith
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hc]; linarith
      · rw [hc]; linarith
      · refine ⟨q, (a : ℤ), hq1, ?_, ?_⟩
        · rw [Int.gcd_natCast_natCast]; exact hcop
        · have hL : |α - ((a : ℤ) : ℝ) / q| ≤ Lq N q := by
            rw [Int.cast_natCast, abs_le]
            constructor <;> linarith
          rcases mem_union.mp hqQ with hqo | hqe
          · obtain ⟨hodd, -, hq150⟩ := mem_Qo hqo
            left
            refine ⟨hodd, ?_, ?_⟩
            · have : (q : ℝ) ≤ 150000 := by exact_mod_cast hq150
              unfold r₀; push_cast; linarith
            · unfold Lq at hL; rw [ite_eq_left hodd] at hL; exact hL
          · obtain ⟨heven, -, -⟩ := mem_Qe hqe
            right
            refine ⟨heven, ?_, ?_⟩
            · unfold r₀; push_cast; linarith
            · unfold Lq at hL
              rw [ite_eq_right (Nat.not_odd_iff_even.mpr heven)] at hL
              exact hL
  -- step 3: disjointness
  have hdisj : Set.Pairwise (↑I : Set (Σ _ : ℕ, ℕ)) (Function.onFun Disjoint (arcSet N)) := by
    rintro ⟨q, a⟩ hi ⟨q', a'⟩ hj hij
    rw [Function.onFun, Set.disjoint_left]
    intro α hα hα'
    simp only [hI, coe_sigma, Set.mem_sigma_iff, mem_coe] at hi hj
    simp only [arcSet, Set.mem_Icc] at hα hα'
    obtain ⟨hqQ, haR⟩ := hi
    obtain ⟨hqQ', haR'⟩ := hj
    obtain ⟨hq1, hq3⟩ := mem_Qset hqQ
    obtain ⟨hq1', hq3'⟩ := mem_Qset hqQ'
    simp only [Res, mem_filter, mem_range] at haR haR'
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have hq0' : (0 : ℝ) < q' := by exact_mod_cast hq1'
    have ht := Lq_le_tiny hN hq1
    have ht' := Lq_le_tiny hN hq1'
    by_cases heq : a * q' = a' * q
    · -- equal fractions: the pairs coincide
      have h1 : q ∣ q' := by
        have : q ∣ a * q' := ⟨a', by rw [heq]; ring⟩
        exact (Nat.Coprime.symm haR.2).dvd_of_dvd_mul_left this
      have h2 : q' ∣ q := by
        have : q' ∣ a' * q := ⟨a, by rw [← heq]; ring⟩
        exact (Nat.Coprime.symm haR'.2).dvd_of_dvd_mul_left this
      have hqq : q = q' := Nat.dvd_antisymm h1 h2
      subst hqq
      have haa : a = a' := Nat.eq_of_mul_eq_mul_right (by omega) heq
      subst haa
      exact hij rfl
    · -- distinct fractions are far apart
      have hne : ((a : ℤ) * q' - (a' : ℤ) * q) ≠ 0 := by
        intro h0
        apply heq
        have : (a : ℤ) * q' = (a' : ℤ) * q := by linarith
        exact_mod_cast this
      have h1 := Int.one_le_abs hne
      have h1' : (1 : ℝ) ≤ |((a : ℝ) * q' - (a' : ℝ) * q)| := by exact_mod_cast h1
      have hdiff : (a : ℝ) / q - a' / q' = ((a : ℝ) * q' - (a' : ℝ) * q) / (q * q') := by
        field_simp
      have hclose : |(a : ℝ) / q - a' / q'| ≤ 2 / 10 ^ 20 := by
        rw [abs_le]; constructor <;> linarith [hα.1, hα.2, hα'.1, hα'.2]
      rw [hdiff, abs_div, abs_of_pos (mul_pos hq0 hq0')] at hclose
      have hqq : (q : ℝ) * q' ≤ 300000 * 300000 := by
        have a1 : (q : ℝ) ≤ 300000 := by exact_mod_cast hq3
        have a2 : (q' : ℝ) ≤ 300000 := by exact_mod_cast hq3'
        nlinarith
      rw [div_le_iff₀ (mul_pos hq0 hq0')] at hclose
      nlinarith
  -- step 4: sum over the arcs
  rw [h1, setIntegral_indicator hMm, hset,
    integral_biUnion_finset (s := arcSet N) I (fun i _ => by unfold arcSet; exact measurableSet_Icc)
      hdisj (fun i _ => by unfold arcSet; exact (continuous_F N).integrableOn_Icc), hI, sum_sigma]
  refine sum_congr rfl fun q hq => sum_congr rfl fun a _ => ?_
  obtain ⟨hq1, -⟩ := mem_Qset hq
  have hL := Lq_pos hN0 hq1
  simp only [arcSet]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_add_left (fun α => F N α) ((a : ℝ) / q)]
  congr 1

end TwoPrimesSquare
