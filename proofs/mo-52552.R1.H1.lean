import OMAReductions.R_mo_52552_R1
import Mathlib
-- Credit: @LordMike

/-! `H₁(G; ℤ) ≅ Gᵃᵇ ⊗ ℤ ≅ Gᵃᵇ`; if it vanishes, `G` is perfect, and a solvable perfect group is
trivial. -/

theorem OMA.solution : OMA.R_mo_52552_R1.H1 := by
  intro G _ _ hsolv h
  have e := groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ)
  have h2 := e.symm.injective.subsingleton
  have h3 : Subsingleton (Additive (Abelianization G)) :=
    (TensorProduct.rid ℤ (Additive (Abelianization G))).symm.injective.subsingleton (β := TensorProduct ℤ (Additive (Abelianization G)) ℤ)
  have htop : commutator G = ⊤ := by
    rw [eq_top_iff]
    intro g _
    rw [← Abelianization.ker_of, MonoidHom.mem_ker]
    exact Additive.ofMul.injective (Subsingleton.elim _ _)
  have hd : ∀ n, derivedSeries G n = ⊤ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [derivedSeries_succ, ih, ← commutator_def, htop]
  obtain ⟨n, hn⟩ := hsolv.solvable
  rw [hd n] at hn
  refine ⟨fun a b => ?_⟩
  have ha : a ∈ (⊥ : Subgroup G) := hn ▸ Subgroup.mem_top a
  have hb : b ∈ (⊥ : Subgroup G) := hn ▸ Subgroup.mem_top b
  rw [Subgroup.mem_bot] at ha hb
  rw [ha, hb]
