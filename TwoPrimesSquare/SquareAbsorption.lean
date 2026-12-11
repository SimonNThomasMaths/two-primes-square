module

public import TwoPrimesSquare.Statement
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Square absorption: Goldbach up to `B` gives every `5 ≤ n < (B/4)² + 4`

If `n - m²` is even and lies in `[4, B]` for some `m ≥ 1`, then Goldbach up to `B` writes
`n - m² = p + q`. For `n < (K + 1)² + 4` with `4K + 4 ≤ B`, one of the two squares just
below `n - 4` works. With `B = 4·10^18` this covers every `5 ≤ n < 10^36 + 4`.

Everything in this file is proved. It uses no external input beyond the Goldbach hypothesis.
-/

set_option autoImplicit false

@[expose] public section

namespace TwoPrimesSquare

theorem five_le_of_isTwoPrimesSq {n : ℕ} (h : IsTwoPrimesSq n) : 5 ≤ n := by
  obtain ⟨p, q, m, hp, hq, hm, rfl⟩ := h
  have h2p := hp.two_le
  have h2q := hq.two_le
  have hm2 : 0 < m ^ 2 := pow_pos hm 2
  omega

theorem isTwoPrimesSq_small (n : ℕ) (h5 : 5 ≤ n) (h8 : n < 8) : IsTwoPrimesSq n := by
  interval_cases n
  · exact ⟨2, 2, 1, Nat.prime_two, Nat.prime_two, one_pos, by norm_num⟩
  · exact ⟨2, 3, 1, Nat.prime_two, Nat.prime_three, one_pos, by norm_num⟩
  · exact ⟨3, 3, 1, Nat.prime_three, Nat.prime_three, one_pos, by norm_num⟩

theorem exists_sq_window (m : ℕ) : ∃ s : ℕ, s * s ≤ m ∧ m < (s + 1) * (s + 1) := by
  induction m with
  | zero => exact ⟨0, by norm_num, by norm_num⟩
  | succ m ih =>
    obtain ⟨s, hs₁, hs₂⟩ := ih
    by_cases h : m + 1 < (s + 1) * (s + 1)
    · exact ⟨s, by omega, h⟩
    · have e₁ : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
      have e₂ : (s + 1 + 1) * (s + 1 + 1) = s * s + 4 * s + 4 := by ring
      exact ⟨s + 1, by omega, by omega⟩

theorem of_goldbachUpTo {B K n : ℕ} (hG : GoldbachUpTo B) (hKB : 4 * K + 4 ≤ B)
    (hn : 8 ≤ n) (hnK : n < (K + 1) * (K + 1) + 4) : IsTwoPrimesSq n := by
  obtain ⟨s, hs₁, hs₂⟩ := exists_sq_window (n - 4)
  have hsK : s ≤ K := by
    by_contra h
    have h' : K + 1 ≤ s := by omega
    have hmul : (K + 1) * (K + 1) ≤ s * s := Nat.mul_le_mul h' h'
    omega
  have hs2 : 2 ≤ s := by
    by_contra h
    have h' : s ≤ 1 := by omega
    interval_cases s <;> omega
  by_cases hpar : Even (n - s * s)
  · have hexp : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
    obtain ⟨p, q, hp, hq, hpq⟩ := hG (n - s * s) (by omega) (by omega) hpar
    refine ⟨p, q, s, hp, hq, by omega, ?_⟩
    have hsq : s ^ 2 = s * s := sq s
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have hexp₁ : (t + 1) * (t + 1) = t * t + 2 * t + 1 := by ring
    have hexp₂ : (t + 1 + 1) * (t + 1 + 1) = t * t + 4 * t + 4 := by ring
    have hev : Even (n - t * t) := by
      rw [Nat.even_iff] at hpar ⊢
      omega
    obtain ⟨p, q, hp, hq, hpq⟩ := hG (n - t * t) (by omega) (by omega) hev
    refine ⟨p, q, t, hp, hq, by omega, ?_⟩
    have hsq : t ^ 2 = t * t := sq t
    omega

/-- Every `5 ≤ n < 10^36` is `p + q + m²`, given Goldbach up to `4·10^18`. -/
theorem isTwoPrimesSq_of_small (hG : GoldbachUpTo (4 * 10 ^ 18)) (n : ℕ)
    (h5 : 5 ≤ n) (hn : n < 10 ^ 36) : IsTwoPrimesSq n := by
  by_cases h8 : 8 ≤ n
  · refine of_goldbachUpTo (K := 10 ^ 18 - 1) hG (by norm_num) h8 ?_
    have hK : (10 ^ 18 - 1 + 1) * (10 ^ 18 - 1 + 1) + 4 = 10 ^ 36 + 4 := by norm_num
    rw [hK]
    omega
  · exact isTwoPrimesSq_small n h5 (by omega)

end TwoPrimesSquare
