import OMAStatements.S_oeis_a219033
-- Credit: @LordMike. Shortened from the proof by @nnkostov.
import Mathlib

open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_oeis_a219033.main := by
  refine Set.infinite_of_injective_forall_mem (f := (434 * 5 ^ ·)) (fun m n h => by simpa using h) fun n => ⟨428 * 5 ^ n, 6 * 5 ^ n, by positivity, by positivity, by ring, ?_, ?_⟩ <;>
  · rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.pow_right n (by norm_num)), isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.pow_right n (by norm_num)), isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.pow_right n (by norm_num)), ← add_mul]
    congr 1
