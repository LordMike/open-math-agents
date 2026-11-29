import OMAReductions.R_opg_wide_partition_conjecture_R1

-- Step opg-wide-partition-conjecture.R1.H1: hypothesis H1 of reduction opg-wide-partition-conjecture.R1
-- Credit: @LordMike

open OMA.S_opg_wide_partition_conjecture

namespace OMA.WideH1

theorem exists_sub_finset (f : ℕ → ℕ) : ∀ (s : Finset ℕ) (μ : Multiset ℕ), μ ≤ s.val.map f →
    ∃ R : Finset ℕ, R ⊆ s ∧ R.val.map f = μ := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro μ h
    refine ⟨∅, subset_refl _, ?_⟩
    simp at h
    simp [h]
  | insert a t ha ih =>
    intro μ h
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons] at h
    by_cases hm : f a ∈ μ
    · obtain ⟨μ', rfl⟩ := Multiset.exists_cons_of_mem hm
      rw [Multiset.cons_le_cons_iff] at h
      obtain ⟨R, hRt, hR⟩ := ih μ' h
      have haR : a ∉ R := fun h' => ha (hRt h')
      refine ⟨insert a R, Finset.insert_subset_insert a hRt, ?_⟩
      rw [Finset.insert_val_of_notMem haR, Multiset.map_cons, hR]
    · rw [Multiset.le_cons_of_notMem hm] at h
      obtain ⟨R, hRt, hR⟩ := ih μ h
      exact ⟨R, hRt.trans (Finset.subset_insert a t), hR⟩

theorem row_bound (g : ℕ → ℕ) (r k M : ℕ) (hrM : r ≤ M)
    (hval : ∀ j < r, g j ∈ Finset.Icc 1 r) (hinj : Set.InjOn g (Set.Iio r)) :
    min k r ≤ ((Finset.range M).filter (fun j => j < r ∧ g j ≤ k)).card := by
  have himg : (Finset.range r).image g = Finset.Icc 1 r := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      exact hval j hj
    · rw [Finset.card_image_of_injOn (by simpa using hinj)]
      simp
  have hsub : Finset.Icc 1 (min k r) ⊆
      ((Finset.range M).filter (fun j => j < r ∧ g j ≤ k)).image g := by
    intro v hv
    have hv' : v ∈ (Finset.range r).image g := by
      rw [himg]; simp only [Finset.mem_Icc] at hv ⊢; omega
    simp only [Finset.mem_image, Finset.mem_range] at hv'
    obtain ⟨j, hj, rfl⟩ := hv'
    simp only [Finset.mem_Icc] at hv
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    exact ⟨j, ⟨by omega, hj, by omega⟩, rfl⟩
  calc min k r = (Finset.Icc 1 (min k r)).card := by simp
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le

theorem col_bound (T : ℕ → ℕ → ℕ) (r : ℕ → ℕ) (R : Finset ℕ) (j k : ℕ)
    (hval : ∀ i, j < r i → 1 ≤ T i j)
    (hcol : ∀ i i', i ≠ i' → j < r i → j < r i' → T i j ≠ T i' j) :
    (R.filter (fun i => j < r i ∧ T i j ≤ k)).card ≤ min k (R.filter (fun i => j < r i)).card := by
  apply le_min
  · calc _ ≤ (Finset.Icc 1 k).card := by
          apply Finset.card_le_card_of_injOn (fun i => T i j)
          · intro i hi
            simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe,
              Finset.mem_Icc] at hi ⊢
            exact ⟨hval i hi.2.1, hi.2.2⟩
          · intro i hi i' hi' h
            by_contra hne
            simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi hi'
            exact hcol i i' hne hi.2.1 hi'.2.1 h
      _ = k := by simp
  · apply Finset.card_le_card
    intro i
    simp only [Finset.mem_filter]
    tauto

theorem double_count (T : ℕ → ℕ → ℕ) (r : ℕ → ℕ) (R : Finset ℕ) (k M : ℕ)
    (hM : ∀ i ∈ R, r i ≤ M)
    (hval : ∀ i, ∀ j < r i, T i j ∈ Finset.Icc 1 (r i))
    (hinj : ∀ i, Set.InjOn (T i) (Set.Iio (r i)))
    (hcol : ∀ i i' j, i ≠ i' → j < r i → j < r i' → T i j ≠ T i' j) :
    ∑ i ∈ R, min k (r i) ≤
      ∑ j ∈ Finset.range M, min k (R.filter (fun i => j < r i)).card := by
  calc ∑ i ∈ R, min k (r i)
      ≤ ∑ i ∈ R, ((Finset.range M).filter (fun j => j < r i ∧ T i j ≤ k)).card :=
        Finset.sum_le_sum fun i hi => row_bound (T i) (r i) k M (hM i hi) (hval i) (hinj i)
    _ = ∑ j ∈ Finset.range M, (R.filter (fun i => j < r i ∧ T i j ≤ k)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun j _ => col_bound T r R j k
        (fun i hi => (Finset.mem_Icc.1 (hval i j hi)).1) (fun i i' => hcol i i' j)

theorem sorted_bound (s : List ℕ) (hs : s.Pairwise (· ≥ ·)) (k M : ℕ) :
    ∑ j ∈ Finset.range M, min k (s.countP (fun p => decide (j < p))) ≤ (s.take k).sum := by
  induction s generalizing k with
  | nil => simp
  | cons a s ih =>
    rw [List.pairwise_cons] at hs
    cases k with
    | zero => simp
    | succ k =>
      have key : ∀ j, min (k + 1) ((a :: s).countP (fun p => decide (j < p))) ≤
          (if j < a then 1 else 0) + min k (s.countP (fun p => decide (j < p))) := by
        intro j
        rw [List.countP_cons]
        by_cases hj : j < a
        · simp [hj]
        · have h0 : s.countP (fun p => decide (j < p)) = 0 := by
            rw [List.countP_eq_zero]
            intro p hp
            have := hs.1 p hp
            simp
            omega
          simp [hj, h0]
      calc _ ≤ ∑ j ∈ Finset.range M, ((if j < a then 1 else 0) +
              min k (s.countP (fun p => decide (j < p)))) :=
            Finset.sum_le_sum fun j _ => key j
        _ = ((Finset.range M).filter (· < a)).card +
              ∑ j ∈ Finset.range M, min k (s.countP (fun p => decide (j < p))) := by
            rw [Finset.sum_add_distrib, Finset.card_filter]
        _ ≤ a + (s.take k).sum := by
            gcongr
            · calc _ ≤ (Finset.range a).card := Finset.card_le_card (by
                    intro x hx
                    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
                    omega)
                _ = a := by simp
            · exact ih hs.2 k
        _ = _ := by simp

theorem swap_sum (r : ℕ → ℕ) (R : Finset ℕ) (N : ℕ) :
    ∑ j ∈ Finset.range N, (R.filter (fun i => j < r i)).card = ∑ i ∈ R, min N (r i) := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.card_filter]
  have : (Finset.range N).filter (fun j => j < r i) = Finset.range (min N (r i)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]

theorem list_sum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem latin_wide (lam : Multiset ℕ) (hL : IsLatin lam) : IsWide lam := by
  obtain ⟨T, hrow, hcol⟩ := hL
  intro μ hμ k
  have hlam : (Finset.range (sortedParts lam).length).val.map (rowLen lam) = lam := by
    rw [Finset.range_val, ← Multiset.coe_range, Multiset.map_coe]
    have : (List.range (sortedParts lam).length).map (rowLen lam) = sortedParts lam := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp [rowLen, List.getElem?_eq_getElem h2]
    rw [this]
    exact Multiset.sort_eq _ _
  obtain ⟨R, -, hR⟩ := exists_sub_finset (rowLen lam) _ μ (hlam ▸ hμ)
  have hc : ∀ j, μ.countP (fun p => j < p) = (R.filter (fun i => j < rowLen lam i)).card := by
    intro j
    rw [← hR, Multiset.countP_map]
    rfl
  have he : ((sortedParts μ : List ℕ) : Multiset ℕ) = μ := Multiset.sort_eq _ _
  have hc' : ∀ j, μ.countP (fun p => j < p) =
      (sortedParts μ).countP (fun p => decide (j < p)) := by
    intro j
    calc μ.countP (fun p => j < p)
        = ((sortedParts μ : List ℕ) : Multiset ℕ).countP (fun p => j < p) := by rw [he]
      _ = _ := Multiset.coe_countP _ _
  have hM : ∀ i ∈ R, rowLen lam i ≤ μ.sup := by
    intro i hi
    apply Multiset.le_sup
    rw [← hR]
    exact Multiset.mem_map_of_mem _ hi
  have hsorted : (sortedParts μ).Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  have hlhs : ((conjugate μ).take k).sum = ∑ i ∈ R, min (min k μ.sup) (rowLen lam i) := by
    rw [conjugate, ← List.map_take, List.take_range, list_sum_range, ← swap_sum]
    exact Finset.sum_congr rfl fun j _ => hc j
  rw [hlhs]
  calc ∑ i ∈ R, min (min k μ.sup) (rowLen lam i) ≤ ∑ i ∈ R, min k (rowLen lam i) :=
        Finset.sum_le_sum fun i _ => by omega
    _ ≤ ∑ j ∈ Finset.range μ.sup, min k (R.filter (fun i => j < rowLen lam i)).card :=
        double_count T (rowLen lam) R k μ.sup hM (fun i => (hrow i).1) (fun i => (hrow i).2) hcol
    _ = ∑ j ∈ Finset.range μ.sup, min k ((sortedParts μ).countP (fun p => decide (j < p))) :=
        Finset.sum_congr rfl fun j _ => by rw [← hc, hc']
    _ ≤ _ := sorted_bound _ hsorted k μ.sup

end OMA.WideH1

theorem OMA.solution : OMA.R_opg_wide_partition_conjecture_R1.H1 := by
  intro n lam h
  exact OMA.WideH1.latin_wide lam.parts h
