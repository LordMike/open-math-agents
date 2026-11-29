import OMAReductions.R_opg_wide_partition_conjecture_R1

-- Step opg-wide-partition-conjecture.R1.H2: hypothesis H2 of reduction opg-wide-partition-conjecture.R1
-- Credit: @LordMike

open OMA.S_opg_wide_partition_conjecture

theorem W2_modcase (a r : ℕ) (ha : a < 2 * r) :
    a % r = a ∨ (r ≤ a ∧ a % r = a - r) := by
  by_cases h : a < r
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · right
    refine ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

theorem W2_rowLen_ge (m : Multiset ℕ) (h : ∀ p ∈ m, Multiset.card m ≤ p) (i : ℕ)
    (hi : i < Multiset.card m) : Multiset.card m ≤ rowLen m i := by
  have hl : i < (sortedParts m).length := by simp [sortedParts, Multiset.length_sort, hi]
  unfold rowLen
  rw [List.getD_eq_getElem _ _ hl]
  apply h
  rw [← Multiset.mem_sort (· ≥ ·)]
  exact List.getElem_mem hl

theorem W2_rowLen_zero (m : Multiset ℕ) (i : ℕ) (hi : Multiset.card m ≤ i) : rowLen m i = 0 := by
  unfold rowLen
  apply List.getD_eq_default
  simp [sortedParts, Multiset.length_sort, hi]

theorem W2_rowLen_anti (m : Multiset ℕ) (i i' : ℕ) (hii : i ≤ i') : rowLen m i' ≤ rowLen m i := by
  by_cases hi' : i' < (sortedParts m).length
  · have hi : i < (sortedParts m).length := by omega
    unfold rowLen
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi']
    have hs : (sortedParts m).Pairwise (· ≥ ·) := Multiset.pairwise_sort m (· ≥ ·)
    rcases Nat.eq_or_lt_of_le hii with h | h
    · subst h; exact le_refl _
    · exact List.pairwise_iff_getElem.mp hs i i' hi hi' h
  · unfold rowLen
    rw [List.getD_eq_default _ _ (by omega)]
    exact Nat.zero_le _

theorem W2_col (m : Multiset ℕ) (h : ∀ p ∈ m, Multiset.card m ≤ p) (i i' j : ℕ) (hii : i < i')
    (hj : j < rowLen m i') :
    (i + j) % rowLen m i + 1 ≠ (i' + j) % rowLen m i' + 1 := by
  have hi' : i' < Multiset.card m := by
    by_contra hc
    rw [W2_rowLen_zero m i' (by omega)] at hj
    omega
  have hA := W2_rowLen_ge m h i (by omega)
  have hB := W2_rowLen_ge m h i' hi'
  have hC := W2_rowLen_anti m i i' hii.le
  generalize rowLen m i = r at *
  generalize rowLen m i' = r' at *
  have h1 := W2_modcase (i + j) r (by omega)
  have h2 := W2_modcase (i' + j) r' (by omega)
  omega

theorem OMA.solution : OMA.R_opg_wide_partition_conjecture_R1.H2 := by
  intro n lam h
  refine ⟨fun i j => (i + j) % rowLen lam.parts i + 1, fun i => ⟨?_, ?_⟩, ?_⟩
  · intro j hj
    have : 0 < rowLen lam.parts i := by omega
    have := Nat.mod_lt (i + j) this
    simp only [Finset.mem_Icc]
    omega
  · intro j hj j' hj' he
    simp only [Set.mem_Iio] at hj hj'
    simp only at he
    have e : (i + j) % rowLen lam.parts i = (i + j') % rowLen lam.parts i := by omega
    have := Nat.ModEq.add_left_cancel' i e
    exact (Nat.ModEq.eq_of_lt_of_lt this hj hj')
  · intro i i' j hne hj hj'
    rcases Nat.lt_or_gt_of_ne hne with h1 | h1
    · exact W2_col lam.parts h i i' j h1 hj'
    · exact fun he => W2_col lam.parts h i' i j h1 hj he.symm
