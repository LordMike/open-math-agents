import OMAReductions.R_mo_232009_R1
import Mathlib
-- Credit: @LordMike

/-! The one-bag tree-decomposition: a single node whose bag is every vertex. -/

theorem OMA.solution : OMA.R_mo_232009_R1.H1 := by
  intro V _ G t _ hc
  refine ⟨Unit, inferInstance, ⊥, fun _ => Set.univ, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨SimpleGraph.connected_iff_exists_forall_reachable _ |>.mpr ⟨(), fun _ => by rfl⟩,
      SimpleGraph.isAcyclic_bot⟩
  · intro v
    exact ⟨(), Set.mem_univ v⟩
  · intro u v _
    exact ⟨(), Set.mem_univ u, Set.mem_univ v⟩
  · intro _ _ _ _ _ _ _
    exact Set.mem_univ _
  · intro _
    have e : G.induce (Set.univ : Set V) ≃g G := SimpleGraph.induceUnivIso G
    exact (SimpleGraph.chromaticNumber_mono_of_hom e.toHom).trans hc
