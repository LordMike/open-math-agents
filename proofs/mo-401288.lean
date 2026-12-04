import OMAStatements.S_mo_401288
import Mathlib
-- Credit: @LordMike

theorem OMA.solution : type_of% @OMA.S_mo_401288.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_401288.E, OMA.S_mo_401288.F, OMA.S_mo_401288.H, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_401288.E, OMA.S_mo_401288.H, Fin.sum_univ_two] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_401288.F, OMA.S_mo_401288.H, Fin.sum_univ_two] <;> norm_num
  · intro A hA
    have h : A 0 0 + A 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hA
    ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_401288.E, OMA.S_mo_401288.F, OMA.S_mo_401288.H]
    linear_combination h
