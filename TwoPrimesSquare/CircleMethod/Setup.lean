module

public import TwoPrimesSquare.Statement
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Positivity

/-!
# The circle-method set-up

All objects depend on `N`. We take `ν = 7/4`, `x = N/ν`, `X = √N`, `η(t) = e^{-t²/2}`,
`ψ(t) = sin²(πt)`, `δ₀ = 8` and `r₀ = 150000`.

* `S(α) = ∑_{√x < p ≤ 8N} log p · η(p/x) e(pα)` (primes),
* `T(α) = ∑_{1 ≤ m ≤ √N} ψ(m/X) e(m²α)`,
* `F(α) = S(α)² T(α) e(-Nα)`,
* `R(N) = ∑_{p + q + m² = N} log p log q η(p/x) η(q/x) ψ(m/X)`.

The major arcs are Helfgott's `𝔐_{δ₀,r₀}` from `Statement.lean`, restricted to `(0, 1]`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TwoPrimesSquare

open MeasureTheory

noncomputable def nu : ℝ := 7 / 4
noncomputable def x (N : ℕ) : ℝ := N / nu
noncomputable def X (N : ℕ) : ℝ := Real.sqrt N
noncomputable def η (t : ℝ) : ℝ := Real.exp (-t ^ 2 / 2)
noncomputable def ψ (t : ℝ) : ℝ := Real.sin (Real.pi * t) ^ 2

/-- Primes `p` with `√x < p ≤ 8N`. Primes above `N` never contribute to `R(N)`; the cut at
`8N = 14x` leaves a Gaussian tail below `x·e^{-98}` in `S`. -/
noncomputable def P (N : ℕ) : Finset ℕ :=
  (Finset.range (8 * N + 1)).filter (fun p => p.Prime ∧ Real.sqrt (x N) < p)

/-- The prime weights `log p · η(p/x)`. -/
noncomputable def w (N p : ℕ) : ℝ := Real.log p * η (p / x N)

noncomputable def S (N : ℕ) (α : ℝ) : ℂ :=
  ∑ p ∈ P N, (w N p : ℂ) * e (p * α)

noncomputable def T (N : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 (Nat.sqrt N), ((ψ (m / X N) : ℝ) : ℂ) * e ((m : ℝ) ^ 2 * α)

noncomputable def F (N : ℕ) (α : ℝ) : ℂ := S N α ^ 2 * T N α * e (-((N : ℝ) * α))

/-- The weighted number of representations `N = p + q + m²`. -/
noncomputable def R (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (Nat.sqrt N), ∑ p ∈ P N, ∑ q ∈ P N,
    if p + q + m ^ 2 = N then w N p * w N q * ψ (m / X N) else 0

def r₀ : ℕ := 150000
noncomputable def δ₀ : ℝ := 8

/-- The major arcs `𝔐_{δ₀,r₀} ∩ (0, 1]`. -/
noncomputable def major (N : ℕ) : Set ℝ := majorArcs δ₀ r₀ (x N) ∩ Set.Ioc 0 1

/-- The minor arcs `(0, 1] \ 𝔐_{δ₀,r₀}`. -/
noncomputable def minor (N : ℕ) : Set ℝ := Set.Ioc 0 1 \ majorArcs δ₀ r₀ (x N)

noncomputable def Imaj (N : ℕ) : ℂ := ∫ α in major N, F N α
noncomputable def Imin (N : ℕ) : ℂ := ∫ α in minor N, F N α

theorem x_pos {N : ℕ} (hN : 0 < N) : 0 < x N := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  unfold x nu; positivity

theorem xX_pos {N : ℕ} (hN : 0 < N) : 0 < x N * X N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hX : 0 < X N := by unfold X; exact Real.sqrt_pos.mpr hN'
  exact mul_pos (x_pos hN) hX

/-- A positive weighted count yields a representation. -/
theorem isTwoPrimesSq_of_R_pos {N : ℕ} (h : 0 < R N) : IsTwoPrimesSq N := by
  by_contra hne
  have h0 : R N = 0 := by
    unfold R
    refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun p hp =>
      Finset.sum_eq_zero fun q hq => ite_eq_right fun hpqm => hne ?_
    simp only [P, Finset.mem_filter, Finset.mem_range] at hp hq
    simp only [Finset.mem_Icc] at hm
    obtain ⟨hm1, -⟩ := hm
    exact ⟨p, q, m, hp.2.1, hq.2.1, by omega, hpqm.symm⟩
  linarith

end TwoPrimesSquare
