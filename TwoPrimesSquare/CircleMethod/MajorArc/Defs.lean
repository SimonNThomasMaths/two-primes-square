module

public import TwoPrimesSquare.CircleMethod.LocalFactors
public import TwoPrimesSquare.CircleMethod.Archimedean
public import TwoPrimesSquare.CircleMethod.Parseval
public import TwoPrimesSquare.CircleMethod.MinorNumerics
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Major arcs: definitions and elementary facts

* `Qo`, `Qe`, `Qset`: the moduli of `𝔐_{δ₀,r₀}` (odd `q ≤ r₀`, even `q ≤ 2r₀`);
* `Res q`: the reduced residues `0 ≤ a < q`;
* `Lq N q`: the half-width of the arcs around `a/q`;
* `S0 N β = x ∫_0^∞ η(t) e(βxt) dt`: the main term of `S` (Helfgott's, with `δ = βx`);
* `Mterm N β = S₀(β)² · X F(βN) · e(-Nβ)` and `Jarc N L = ∫_{-L}^{L} Mterm`;
* `muphi q = μ(q)/φ(q)`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TwoPrimesSquare

open Finset

/-- Odd moduli `q ≤ r₀`. -/
def Qo : Finset ℕ := (Icc 1 r₀).filter Odd

/-- Even moduli `q ≤ 2r₀`. -/
def Qe : Finset ℕ := (Icc 1 (2 * r₀)).filter Even

/-- All moduli of the major arcs. -/
def Qset : Finset ℕ := Qo ∪ Qe

/-- The reduced residues `0 ≤ a < q`. -/
def Res (q : ℕ) : Finset ℕ := (range q).filter (fun a => a.Coprime q)

/-- The half-width of the arcs around `a/q` in `𝔐_{δ₀,r₀}`. -/
noncomputable def Lq (N q : ℕ) : ℝ :=
  if Odd q then δ₀ * r₀ / (2 * q * x N) else δ₀ * r₀ / (q * x N)

/-- `S₀(β) = x ∫_0^∞ η(t) e(βxt) dt`. -/
noncomputable def S0 (N : ℕ) (β : ℝ) : ℂ :=
  (x N : ℂ) * ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t ^ 2 / 2) : ℂ) * e (β * x N * t)

/-- The integrand of the singular integral. -/
noncomputable def Mterm (N : ℕ) (β : ℝ) : ℂ :=
  S0 N β ^ 2 * ((X N : ℂ) * Fk (β * N)) * e (-((N : ℝ) * β))

/-- The truncated singular integral. -/
noncomputable def Jarc (N : ℕ) (L : ℝ) : ℂ := ∫ β in (-L)..L, Mterm N β

/-- `μ(q)/φ(q)`. -/
noncomputable def muphi (q : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((Nat.totient q : ℕ) : ℂ)

theorem disjoint_Qo_Qe : Disjoint Qo Qe := by
  rw [Finset.disjoint_left]
  intro q h1 h2
  simp only [Qo, Qe, mem_filter] at h1 h2
  exact (Nat.not_even_iff_odd.mpr h1.2) h2.2

theorem mem_Qo {q : ℕ} (hq : q ∈ Qo) : Odd q ∧ 1 ≤ q ∧ q ≤ 150000 := by
  simp only [Qo, mem_filter, mem_Icc, r₀] at hq
  exact ⟨hq.2, hq.1.1, hq.1.2⟩

theorem mem_Qe {q : ℕ} (hq : q ∈ Qe) : Even q ∧ 1 ≤ q ∧ q ≤ 300000 := by
  simp only [Qe, mem_filter, mem_Icc, r₀] at hq
  exact ⟨hq.2, hq.1.1, hq.1.2⟩

theorem mem_Qset {q : ℕ} (hq : q ∈ Qset) : 1 ≤ q ∧ q ≤ 300000 := by
  rcases mem_union.mp hq with h | h
  · obtain ⟨-, h1, h2⟩ := mem_Qo h; omega
  · obtain ⟨-, h1, h2⟩ := mem_Qe h; omega

theorem card_Res (q : ℕ) : (Res q).card = Nat.totient q := by
  rw [Nat.totient_eq_card_coprime]
  unfold Res
  congr 1
  exact Finset.filter_congr (fun a _ => Nat.coprime_comm)

theorem card_Qo_le : (Qo.card : ℝ) ≤ 150000 := by
  have h : Qo.card ≤ 150000 := by
    unfold Qo
    refine (card_filter_le _ _).trans ?_
    simp [r₀]
  exact_mod_cast h

theorem δr : δ₀ * (r₀ : ℝ) = 1200000 := by unfold δ₀ r₀; norm_num

theorem Lq_pos {N q : ℕ} (hN : 0 < N) (hq : 1 ≤ q) : 0 < Lq N q := by
  have hx := x_pos hN
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  unfold Lq
  split_ifs <;> rw [δr] <;> positivity

theorem Lq_le {N q : ℕ} (hN : 0 < N) (hq : 1 ≤ q) : Lq N q ≤ 1200000 / (q * x N) := by
  have hx := x_pos hN
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hqx : 0 < (q : ℝ) * x N := mul_pos hq' hx
  unfold Lq
  split_ifs
  · rw [δr]
    apply div_le_div_of_nonneg_left (by norm_num) hqx
    nlinarith
  · exact le_of_eq (by rw [δr])

theorem Lq_odd {N q : ℕ} (hq : Odd q) : Lq N q = 600000 / (q * x N) := by
  unfold Lq
  rw [ite_eq_left hq, δr]
  ring

theorem norm_muphi_le {q : ℕ} (hq : 1 ≤ q) : ‖muphi q‖ ≤ 1 / (Nat.totient q : ℝ) := by
  unfold muphi
  rw [norm_div, Complex.norm_natCast]
  have hμ : ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq
  exact div_le_div_of_nonneg_right hμ hφ.le

theorem sum_inv_Qset_le : ∑ q ∈ Qset, (1 / (q : ℝ)) ≤ 14 := by
  have hsub : Qset ⊆ Icc 1 300000 := fun q hq => mem_Icc.mpr (mem_Qset hq)
  have h1 : ∑ q ∈ Qset, (1 / (q : ℝ)) ≤ ∑ q ∈ Icc (1 : ℕ) 300000, (1 / (q : ℝ)) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h2 : ∑ q ∈ Icc (1 : ℕ) 300000, (1 / (q : ℝ)) = (harmonic 300000 : ℝ) := by
    rw [harmonic]
    push_cast
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    refine sum_congr rfl fun i _ => ?_
    push_cast
    ring
  have h3 := harmonic_le_one_add_log 300000
  have h4 : Real.log 300000 ≤ 13 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h := exp_nat_ge 13
    push_cast at h
    linarith [show (300000 : ℝ) ≤ (2718 / 1000) ^ 13 by norm_num]
  have h3' : ((harmonic 300000 : ℚ) : ℝ) ≤ 1 + Real.log 300000 := by exact_mod_cast h3
  linarith

end TwoPrimesSquare
