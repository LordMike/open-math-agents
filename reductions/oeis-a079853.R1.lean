import OMAStatements.S_oeis_a079853
import Mathlib

/-!
# Reduction of A079853 (primes with (p-2)! = 1 mod p^2)

The statement has two parts. The second part (Ordowski's conjecture, 2020) says that the sum of
`k^(1-p)` over `1 ≤ k ≤ p-1` is `-1` modulo `p^2` exactly when `(p-2)! ≡ 1 (mod p^2)`. It follows
from Lerch's formula (1905): the sum of the Fermat quotients `q_p(k)` over `1 ≤ k ≤ p-1` is
congruent to the Wilson quotient `W_p` modulo `p`. Indeed `k^(1-p) ≡ 1 - p q_p(k) (mod p^2)`, so the
sum is `p - 1 - p W_p`, which is `-1` iff `W_p ≡ 1 (mod p)`, that is iff `(p-1)! ≡ p - 1 (mod p^2)`,
that is iff `(p-2)! ≡ 1 (mod p^2)`. This is `H1`.

`H2` is the first part, Zhi-Wei Sun's conjecture (2009): every odd term is `3 (mod 8)`. The known
terms are 2, 3, 11, 107, 4931 and there are no others below 4 * 10^11; it is open.
-/

namespace OMA.R_oeis_a079853_R1

/-- Ordowski's characterisation of the odd terms (a consequence of Lerch's formula). -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 2 < p →
    (∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod (p ^ 2)) ^ (p - 1))⁻¹ = (-1 : ZMod (p ^ 2)) ↔
      Nat.factorial (p - 2) ≡ 1 [MOD p ^ 2])

/-- Sun's conjecture: every odd prime with `(p-2)! ≡ 1 (mod p^2)` is `3 (mod 8)`. Open. -/
def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 2 < p →
    Nat.factorial (p - 2) ≡ 1 [MOD p ^ 2] → p % 8 = 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a079853.main := by
  intro h1 h2
  exact ⟨h2, h1⟩

end OMA.R_oeis_a079853_R1
