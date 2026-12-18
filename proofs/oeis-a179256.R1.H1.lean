import OMAReductions.R_oeis_a179256_R1

-- Step oeis-a179256.R1.H1
-- Credit: @LordMike. Shortened from the proof by @Deldor14.
-- Central primes from V. Shevelev's OEIS A179256, https://oeis.org/A179256.
-- The two short counts exclude every prime strictly between successive endpoints.
open Nat

theorem G {p k : ℕ} (hp : p.Prime) (c : count (fun t => (p + 1 + t).Prime) k = 0) :
    count Nat.Prime (p + 1 + k) = count Nat.Prime p + 1 := by
  rw [count_add, c, count_succ, if_pos hp]

theorem R (n p k j : ℕ) (c : p.Prime ∧ (p + 1 + k).Prime ∧ (p + 1 + k + 1 + j).Prime ∧
    count (fun t => (p + 1 + t).Prime) k = 0 ∧ count (fun t => (p + 1 + k + 1 + t).Prime) j = 0 ∧
    k + 1 = n * (j + 1)) : ∃ i, 1 ≤ i ∧ nth Nat.Prime i - nth Nat.Prime (i - 1) =
      n * (nth Nat.Prime (i + 1) - nth Nat.Prime i) := by
  obtain ⟨hp, hq, hr, c, e, h⟩ := c
  have a := G hp c
  refine ⟨count Nat.Prime (p + 1 + k), by omega, ?_⟩
  rw [← G hq e, a, Nat.add_sub_cancel, nth_count hp, ← a, nth_count hq, nth_count hr]
  grind

theorem OMA.solution : OMA.R_oeis_a179256_R1.H1 := by
  intro n hn hle
  apply R n ([0,47,7,23,6397,139,509,84871,1933,1259,43331,1129,4523,933073,2971,6917].getD n 0)
    (n * (2 + n % 3 % 2 * 4) - 1) (1 + n % 3 % 2 * 4)
  interval_cases n <;> norm_num [List.getD] <;> constructor <;>
    refine count_of_forall_not fun t ht => ?_ <;> interval_cases t <;> norm_num
