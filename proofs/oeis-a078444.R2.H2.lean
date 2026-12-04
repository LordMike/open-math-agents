import OMAReductions.R_oeis_a078444_R2
import Mathlib
-- Credit: @LordMike

theorem OMA.solution : OMA.R_oeis_a078444_R2.H2 := by
  intro a b ha hab h
  have hx := Real.sq_sqrt ha.le
  have hy := Real.sq_sqrt (ha.le.trans hab)
  have hx0 := Real.sqrt_nonneg a
  have hy0 := Real.sqrt_nonneg b
  rw [Real.sqrt_mul ha.le]
  have hxy : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  nlinarith [mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 hxy), mul_nonneg (sub_nonneg.2 hxy) (sub_pos.2 h).le]
