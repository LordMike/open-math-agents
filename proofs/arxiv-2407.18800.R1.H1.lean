import OMAReductions.R_arxiv_2407_18800_R1
import Mathlib
-- Credit: @LordMike

/-! Greedy list colouring of a 4-degenerate graph, by induction on the size of the coloured set
(the argument of the mo-37923.R1.H1 step, with colours taken from the lists). -/

theorem OMA.solution : OMA.R_arxiv_2407_18800_R1.H1 := by
  intro n G _ _ _ hdeg L hL
  classical
  have key : ∀ m : ℕ, ∀ W : Finset (Fin n), W.card = m →
      ∃ c : Fin n → ℕ, (∀ v ∈ W, c v ∈ L v) ∧
        ∀ u ∈ W, ∀ v ∈ W, G.Adj u v → c u ≠ c v := by
    intro m
    induction m with
    | zero =>
      intro W hW
      rw [Finset.card_eq_zero] at hW
      subst hW
      exact ⟨fun _ => 0, by simp, by simp⟩
    | succ m ih =>
      intro W hW
      have hne : W.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨v, hv, hdv⟩ := hdeg W hne
      obtain ⟨c, hcL, hc⟩ := ih (W.erase v) (by rw [Finset.card_erase_of_mem hv, hW]; rfl)
      obtain ⟨col, hcolL, hcol⟩ : ∃ col ∈ L v,
          col ∉ (W.filter (fun u => G.Adj v u)).image c := by
        by_contra hno
        simp only [not_exists, not_and, not_not] at hno
        have hsub : L v ⊆ (W.filter (fun u => G.Adj v u)).image c := fun x hx => hno x hx
        have h1 := Finset.card_le_card hsub
        have h2 := (Finset.card_image_le (s := W.filter (fun u => G.Adj v u)) (f := c))
        rw [hL v] at h1
        omega
      refine ⟨Function.update c v col, ?_, ?_⟩
      · intro a ha
        by_cases hav : a = v
        · subst hav
          rw [Function.update_self]
          exact hcolL
        · rw [Function.update_of_ne hav]
          exact hcL a (Finset.mem_erase.2 ⟨hav, ha⟩)
      intro a ha b hb hab
      by_cases hav : a = v
      · subst hav
        have hba : b ≠ a := (G.ne_of_adj hab).symm
        rw [Function.update_self, Function.update_of_ne hba]
        intro h
        apply hcol
        rw [h]
        exact Finset.mem_image_of_mem c (Finset.mem_filter.2 ⟨hb, hab⟩)
      · by_cases hbv : b = v
        · subst hbv
          rw [Function.update_self, Function.update_of_ne hav]
          intro h
          apply hcol
          rw [← h]
          exact Finset.mem_image_of_mem c (Finset.mem_filter.2 ⟨ha, hab.symm⟩)
        · rw [Function.update_of_ne hav, Function.update_of_ne hbv]
          exact hc a (Finset.mem_erase.2 ⟨hav, ha⟩) b (Finset.mem_erase.2 ⟨hbv, hb⟩) hab
  obtain ⟨c, hcL, hc⟩ := key _ Finset.univ rfl
  exact ⟨c, fun v => hcL v (Finset.mem_univ _),
    fun u v h => hc u (Finset.mem_univ _) v (Finset.mem_univ _) h⟩
