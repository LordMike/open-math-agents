import OMAReductions.R_arxiv_2007_00967_R1
import Mathlib
-- Credit: @LordMike

/-! With a unique Sylow `p`-subgroup the right-hand side is `1`; the elements of a Sylow
subgroup `P` are `p`-elements, so their number is at least `|P| = p ^ v_p(|G|)`. -/

theorem OMA.solution : OMA.R_arxiv_2007_00967_R1.H1 := by
  intro p hp G _ _ h1
  have : Fact p.Prime := ⟨hp⟩
  rw [h1, Nat.cast_one, Real.one_rpow]
  let P : Sylow p G := default
  have hP : Nat.card P = OMA.S_arxiv_2007_00967.sylowOrder p G := P.card_eq_multiplicity
  have hle : OMA.S_arxiv_2007_00967.sylowOrder p G ≤ OMA.S_arxiv_2007_00967.numPElements p G := by
    rw [← hP, OMA.S_arxiv_2007_00967.numPElements]
    exact Nat.card_le_card_of_injective
      (fun x : P => (⟨x.1, IsPGroup.exists_orderOf_eq_pow P.isPGroup' x |>.imp
        fun k hk => by rw [← hk, Subgroup.orderOf_coe]⟩ : {g : G // ∃ k : ℕ, orderOf g = p ^ k}))
      (fun x y hxy => Subtype.ext (by simpa using congrArg Subtype.val hxy))
  have hpos : 0 < OMA.S_arxiv_2007_00967.sylowOrder p G := by
    rw [OMA.S_arxiv_2007_00967.sylowOrder]
    exact pow_pos hp.pos _
  rw [ge_iff_le, le_div_iff₀ (by exact_mod_cast hpos), one_mul]
  exact_mod_cast hle
