import OMAReductions.R_mo_462321_R1
import Mathlib
-- Credit: @LordMike

theorem OMA.solution : OMA.R_mo_462321_R1.H1 := by
  intro h
  have hinj : Function.Injective (fun k : ℕ => OMA.S_mo_462321.f^[k] 7) := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact absurd hij (h i j hlt)
    · exact heq
    · exact absurd hij.symm (h j i hgt)
  exact hinj.nat_tendsto_atTop
