import OMAReductions.R_mo_446494_R1
import Mathlib
-- Credit: @LordMike

/-! Differentiate `∑ α_i^3 = P x + Q` and take the constant coefficient:
`P = ∑ 3 α_i(0)^2 α_i'(0)`, a multiple of 3 when the coefficients are integers. -/

open Polynomial

theorem OMA.solution : OMA.R_mo_446494_R1.H1 := by
  intro α P Q hint hsum
  choose w hw using hint
  have h1 := congrArg (fun f => (Polynomial.derivative f).coeff 0) hsum
  simp only [map_sum, Polynomial.derivative_pow, Polynomial.derivative_add,
    Polynomial.derivative_C_mul_X, Polynomial.derivative_C, add_zero, Polynomial.finsetSum_coeff,
    Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero,
    Polynomial.coeff_derivative, hw] at h1
  have hpow : ∀ i, (α i ^ 2).coeff 0 = ((w i 0 : ℤ) : ℚ) ^ 2 := by
    intro i
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero, hw]
  have h2 : P = ∑ i : Fin 4, 3 * ((w i 0) ^ 2 * w i 1) := by
    have : (P : ℚ) = ∑ i : Fin 4, ((3 * ((w i 0) ^ 2 * w i 1) : ℤ) : ℚ) := by
      rw [← h1]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      norm_num
      rw [hpow]
      ring
    exact_mod_cast this
  rw [h2]
  exact Finset.dvd_sum fun i _ => Dvd.intro _ rfl
