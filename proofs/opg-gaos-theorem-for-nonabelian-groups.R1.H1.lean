import OMAReductions.R_opg_gaos_theorem_for_nonabelian_groups_R1

-- Step opg-gaos-theorem-for-nonabelian-groups.R1.H1: hypothesis H1 of reduction opg-gaos-theorem-for-nonabelian-groups.R1
-- Credit: @LordMike

open OMA.S_opg_gaos_theorem_for_nonabelian_groups

lemma h1_prod_filter {G : Type} [Group G] (A : ℕ → G) (n : ℕ) (hA : ∀ k, n ≤ k → A k = 1)
    (l : List ℕ) : ((l.filter (fun x => decide (x < n))).map A).prod = (l.map A).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases h : x < n
    · simp [h, ih]
    · have := hA x (by omega)
      simp [h, ih, this]

lemma h1_bad_seq {G : Type} [Group G] [Fintype G] (n M : ℕ) (b : Fin n → G)
    (hb : ∀ l, 0 < l → ¬ HasProdOneSubseq b l) (hM : M ≤ n + (Fintype.card G - 1)) :
    ¬ HasProdOneSubseq (fun i : Fin M => if h : (i : ℕ) < n then b ⟨i, h⟩ else 1)
      (Fintype.card G) := by
  rintro ⟨j, hj, hprod⟩
  let A : ℕ → G := fun k => if h : k < n then b ⟨k, h⟩ else 1
  have hA : ∀ k, n ≤ k → A k = 1 := fun k hk => by simp [A, not_lt.mpr hk]
  let u : List ℕ := (List.ofFn fun i => (j i : ℕ)).filter (fun x => decide (x < n))
  have hinj : Function.Injective (fun i => (j i : ℕ)) := fun x y h => hj (Fin.ext h)
  have hnd : u.Nodup := (List.nodup_ofFn.mpr hinj).filter _
  have hmem : ∀ x ∈ u, x < n := by
    intro x hx
    simpa [u] using (List.mem_filter.mp hx).2
  have hprod2 : (u.map A).prod = 1 := by
    have e : (List.ofFn fun i => A (j i)) = (List.ofFn fun i => (j i : ℕ)).map A := by
      rw [List.map_ofFn]; rfl
    show (((List.ofFn fun i => (j i : ℕ)).filter (fun x => decide (x < n))).map A).prod = 1
    rw [h1_prod_filter A n hA, ← e]
    exact hprod
  have hpos : 0 < u.length := by
    by_contra hz
    have hu : u = [] := List.length_eq_zero_iff.mp (by omega)
    have hge : ∀ i, n ≤ (j i : ℕ) := by
      intro i
      by_contra hlt
      have : (j i : ℕ) ∈ u := by
        simp only [u, List.mem_filter, List.mem_ofFn]
        exact ⟨⟨i, rfl⟩, by simpa using not_le.mp hlt⟩
      rw [hu] at this
      simp at this
    let g : Fin (Fintype.card G) → Fin (M - n) := fun i => ⟨(j i : ℕ) - n, by
      have := (j i).isLt
      have := hge i
      omega⟩
    have hg : Function.Injective g := by
      intro x y h
      have h1 := congrArg Fin.val h
      simp only [g] at h1
      have := hge x
      have := hge y
      exact hj (Fin.ext (by omega))
    have := Fintype.card_le_of_injective g hg
    simp at this
    have := Fintype.card_pos (α := G)
    omega
  let j' : Fin u.length → Fin n := fun i => ⟨u.get i, hmem _ (List.get_mem _ _)⟩
  refine hb u.length hpos ⟨j', ?_, ?_⟩
  · intro x y h
    have h1 := congrArg Fin.val h
    simp only [j'] at h1
    exact (List.nodup_iff_injective_get.mp hnd) h1
  · rw [← hprod2]
    congr 1
    refine List.ext_getElem (by simp) ?_
    intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_map, j', A]
    have hi : i < u.length := by simpa using h2
    have := hmem (u[i]'hi) (List.getElem_mem hi)
    simp [this]

lemma h1_nonempty {G : Type} [Group G] [Fintype G] :
    ∃ m : ℕ, ∀ a : Fin m → G, HasProdOneSubseq a (Fintype.card G) := by
  classical
  refine ⟨Fintype.card G * (Fintype.card G - 1) + 1, fun a => ?_⟩
  obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := a)
    (n := Fintype.card G - 1) (by simp)
  have hpos := Fintype.card_pos (α := G)
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter (fun x => a x = y)) (n := Fintype.card G) (by omega)
  refine ⟨fun i => T.orderEmbOfFin hTc i, (T.orderEmbOfFin hTc).injective, ?_⟩
  have hv : ∀ i, a (T.orderEmbOfFin hTc i) = y := by
    intro i
    have := hT (T.orderEmbOfFin_mem hTc i)
    simpa using this
  simp only [hv, List.ofFn_const, List.prod_replicate]
  rw [← Nat.card_eq_fintype_card]; exact pow_card_eq_one'

theorem OMA.solution : OMA.R_opg_gaos_theorem_for_nonabelian_groups_R1.H1 := by
  intro G _ _
  obtain ⟨m, hm⟩ := h1_nonempty (G := G)
  have hmem : s' G ∈ {m : ℕ | ∀ a : Fin m → G, HasProdOneSubseq a (Fintype.card G)} :=
    Nat.sInf_mem ⟨m, hm⟩
  have hmem' : ∀ a : Fin (s' G) → G, HasProdOneSubseq a (Fintype.card G) := hmem
  by_contra hlt
  push Not at hlt
  have hpos := Fintype.card_pos (α := G)
  have hcard : Fintype.card G ≤ s' G := by
    obtain ⟨j, hj, _⟩ := hmem' (fun _ => 1)
    simpa using Fintype.card_le_of_injective j hj
  by_cases hs : s G = 0
  · omega
  have hns : s G - 1 ∉ {m : ℕ | ∀ a : Fin m → G, ∃ ℓ, 0 < ℓ ∧ HasProdOneSubseq a ℓ} :=
    Nat.notMem_of_lt_sInf (show s G - 1 < sInf _ from by unfold s; unfold s at hs; omega)
  simp only [Set.mem_ofPred_eq, not_forall, not_exists, not_and] at hns
  obtain ⟨b, hb⟩ := hns
  exact h1_bad_seq (s G - 1) (s' G) b hb (by omega) (hmem' _)
