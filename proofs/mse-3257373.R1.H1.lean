import OMAReductions.R_mse_3257373_R1

-- Credit: @LordMike. Shortened from the merged proof.
open OMA.S_mse_3257373

private lemma z (n : ℕ) : floorZetaNeg n = ⌊(-1 : ℚ) ^ n * bernoulli (n + 1) / (n + 1)⌋ := by
  rw [floorZetaNeg, riemannZeta_neg_nat_eq_bernoulli, ← Rat.floor_cast (α := ℝ)]
  norm_cast

theorem OMA.solution : OMA.R_mse_3257373_R1.H1 := by
  refine ⟨fun k hk => ?_, fun j => ?_, ?_⟩ <;> rw [z]
  · simp [bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega)]
  · have h := le_hasSum (hasSum_zeta_nat (k := 2 * j + 1) (by omega)) 1 fun n _ => by positivity
    rw [Even.neg_one_pow ⟨j + 1, by ring⟩, le_div_iff₀ (by positivity)] at h
    have := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h) (by positivity)
    rw [Int.floor_lt, Odd.neg_one_pow ⟨2 * j, by ring⟩, show 4 * j + 1 + 1 = 2 * (2 * j + 1) by ring]
    simp [neg_div]
    exact div_pos (by exact_mod_cast this) (by positivity)
  · have h : ∀ n < 26, ∑ k ∈ Finset.range n, (n.choose k : ℚ) * bernoulli' k = n := fun n _ => sum_bernoulli' n
    norm_num [Finset.sum_range_succ, Nat.forall_lt_succ_right, Nat.choose, -sum_bernoulli'] at h
    have b : bernoulli' 24 = -236364091 / 2730 := by grind
    norm_num [bernoulli, b, Int.floor_eq_iff]