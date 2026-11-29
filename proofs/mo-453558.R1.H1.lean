import OMAReductions.R_mo_453558_R1
import Mathlib
-- Credit: @LordMike

/-! A longest path is at least as long as a Hamiltonian path, so it visits every vertex. -/

theorem OMA.solution : OMA.R_mo_453558_R1.H1 := by
  intro V _ G hG ⟨a, b, h, hpath, hall⟩
  classical
  obtain ⟨x⟩ := hG.nonempty
  refine ⟨{x}, by simp, fun u v p hp => ⟨x, Finset.mem_singleton_self x, ?_⟩⟩
  have hl := hp.2 a b h hpath
  have h1 : h.support.toFinset = Finset.univ := by
    ext y
    simp [hall y]
  have h2 : h.support.toFinset.card = h.length + 1 := by
    rw [List.toFinset_card_of_nodup hpath.support_nodup, SimpleGraph.Walk.length_support]
  have h3 : p.support.toFinset.card = p.length + 1 := by
    rw [List.toFinset_card_of_nodup hp.1.support_nodup, SimpleGraph.Walk.length_support]
  have h5 : (Finset.univ : Finset V).card ≤ p.support.toFinset.card := by
    rw [← h1, h2, h3]
    omega
  have h4 : p.support.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by simpa using h5))
  have hx : x ∈ p.support.toFinset := by
    rw [h4]
    exact Finset.mem_univ x
  simpa using hx
