import OMAStatements.S_mo_449548
import Mathlib
-- Credit: @LordMike

namespace MO449

open scoped InnerProductSpace ComplexConjugate

theorem s_alg (u uc : Fin 4 → Fin 2 → ℂ) :
    ((uc 0 0 * u 1 0 + uc 0 1 * u 1 1) * (uc 2 0 * u 3 0 + uc 2 1 * u 3 1)
      + (uc 0 0 * u 3 0 + uc 0 1 * u 3 1) * (uc 2 0 * u 1 0 + uc 2 1 * u 1 1))
    * ((uc 1 0 * u 0 0 + uc 1 1 * u 0 1) * (uc 3 0 * u 2 0 + uc 3 1 * u 2 1)
      + (uc 3 0 * u 0 0 + uc 3 1 * u 0 1) * (uc 1 0 * u 2 0 + uc 1 1 * u 2 1))
    = (∑ i, ∑ j, (u 0 i * uc 0 j) * (u 1 j * uc 1 i)) * (∑ i, ∑ j, (u 2 i * uc 2 j) * (u 3 j * uc 3 i))
      + (∑ i, ∑ j, (u 0 i * uc 0 j) * (u 3 j * uc 3 i)) * (∑ i, ∑ j, (u 2 i * uc 2 j) * (u 1 j * uc 1 i))
      + ∑ k, ∑ i, ∑ l, ∑ j, (u 0 k * uc 0 i) * (u 1 i * uc 1 l) * (u 2 l * uc 2 j) * (u 3 j * uc 3 k)
      + ∑ k, ∑ i, ∑ l, ∑ j, (u 0 k * uc 0 i) * (u 3 i * uc 3 l) * (u 2 l * uc 2 j) * (u 1 j * uc 1 k) := by
  simp only [Fin.sum_univ_two]
  ring

theorem spin (p q : Fin 4 → ℂ) (x y z : Fin 4 → ℝ)
    (h00 : ∀ a, p a * conj (p a) = (1 + z a) / 2)
    (h01 : ∀ a, p a * conj (q a) = (x a - y a * Complex.I) / 2)
    (h10 : ∀ a, q a * conj (p a) = (x a + y a * Complex.I) / 2)
    (h11 : ∀ a, q a * conj (q a) = (1 - z a) / 2)
    (_hn : ∀ a, x a ^ 2 + y a ^ 2 + z a ^ 2 = 1) :
    4 * Complex.normSq ((conj (p 0) * p 1 + conj (q 0) * q 1) * (conj (p 2) * p 3 + conj (q 2) * q 3)
        + (conj (p 0) * p 3 + conj (q 0) * q 3) * (conj (p 2) * p 1 + conj (q 2) * q 1))
      = 2 * (1 + (x 0 * x 1 + y 0 * y 1 + z 0 * z 1)) * (1 + (x 2 * x 3 + y 2 * y 3 + z 2 * z 3))
        + 2 * (1 + (x 0 * x 3 + y 0 * y 3 + z 0 * z 3)) * (1 + (x 1 * x 2 + y 1 * y 2 + z 1 * z 2))
        - (1 - (x 0 * x 2 + y 0 * y 2 + z 0 * z 2)) * (1 - (x 1 * x 3 + y 1 * y 3 + z 1 * z 3)) := by
  have key := s_alg (fun a => ![p a, q a]) (fun a => ![conj (p a), conj (q a)])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    h00, h01, h10, h11] at key
  apply Complex.ofReal_injective
  push_cast
  rw [← Complex.mul_conj]
  simp only [map_add, map_mul, Complex.conj_conj]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (norm := skip) 4 * key
  ring_nf
  simp only [hI, Complex.I_pow_four]
  ring_nf


open scoped InnerProductSpace ComplexConjugate

theorem p_add (u w : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    1 + ⟪u, w⟫_ℝ = ‖u + w‖ ^ 2 / 2 := by
  rw [norm_add_sq_real, hu, hw]; ring

theorem p_sub (u w : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    1 - ⟪u, w⟫_ℝ = ‖u - w‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real, hu, hw]; ring

theorem p_ptolemy (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    ‖v 0 - v 2‖ * ‖v 1 - v 3‖ ≤ ‖v 0 + v 1‖ * ‖v 2 + v 3‖ + ‖v 0 + v 3‖ * ‖v 1 + v 2‖ := by
  have h := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist (v 0) (-(v 1)) (v 2) (-(v 3))
  simp only [dist_eq_norm, sub_neg_eq_add] at h
  have e1 : ‖-v 1 + v 3‖ = ‖v 1 - v 3‖ := by
    rw [← norm_neg, neg_add, neg_neg, ← sub_eq_add_neg]
  have e2 : ‖-v 1 - v 2‖ = ‖v 1 + v 2‖ := by
    rw [← norm_neg, neg_sub, sub_neg_eq_add, add_comm]
  rw [e1, e2] at h
  linarith

theorem p_alg (a b c f : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : c ≤ a + b)
    (hf : 4 * f = (a - b) ^ 2 + (a + b - c) * (a + b + c)) :
    0 ≤ f ∧ (f = 0 ↔ a = b ∧ c = 2 * a) := by
  have h1 : 0 ≤ (a - b) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (a + b - c) * (a + b + c) := mul_nonneg (by linarith) (by linarith)
  refine ⟨by linarith, fun h0 => ?_, fun ⟨hab, hca⟩ => ?_⟩
  · have e1 : (a - b) ^ 2 = 0 := by linarith
    have e2 : (a + b - c) * (a + b + c) = 0 := by linarith
    have hab : a = b := by nlinarith
    rcases mul_eq_zero.mp e2 with e | e
    · exact ⟨hab, by linarith⟩
    · exact ⟨hab, by linarith⟩
  · subst hab hca
    linarith [show (a - a) ^ 2 + (a + a - 2 * a) * (a + a + 2 * a) = 0 by ring]

theorem ineq (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (hv : ∀ a, ‖v a‖ = 1) (f : ℝ)
    (hf : f = 2 * (1 + ⟪v 0, v 1⟫_ℝ) * (1 + ⟪v 2, v 3⟫_ℝ) + 2 * (1 + ⟪v 0, v 3⟫_ℝ) * (1 + ⟪v 1, v 2⟫_ℝ)
        - (1 - ⟪v 0, v 2⟫_ℝ) * (1 - ⟪v 1, v 3⟫_ℝ)) :
    0 ≤ f ∧
    (f = 0 ↔ ‖v 0 + v 1‖ * ‖v 2 + v 3‖ = ‖v 0 + v 3‖ * ‖v 1 + v 2‖ ∧
      ‖v 0 - v 2‖ * ‖v 1 - v 3‖ = 2 * (‖v 0 + v 1‖ * ‖v 2 + v 3‖)) := by
  rw [p_add _ _ (hv 0) (hv 1), p_add _ _ (hv 2) (hv 3), p_add _ _ (hv 0) (hv 3),
    p_add _ _ (hv 1) (hv 2), p_sub _ _ (hv 0) (hv 2), p_sub _ _ (hv 1) (hv 3)] at hf
  refine p_alg _ _ _ f (by positivity) (by positivity) (by positivity) (p_ptolemy v) ?_
  rw [hf]; ring


open scoped InnerProductSpace ComplexConjugate



theorem t_innerR (u w : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, w⟫_ℝ = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem t_innerC (u w : EuclideanSpace ℂ (Fin 2)) :
    ⟪u, w⟫_ℂ = conj (u 0) * w 0 + conj (u 1) * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem t_norm (u : EuclideanSpace ℝ (Fin 3)) (h : ‖u‖ = 1) :
    u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
  have h2 := EuclideanSpace.real_norm_sq_eq u
  rw [h, Fin.sum_univ_three] at h2
  simpa using h2.symm

theorem top : ∀ v : Fin 4 → EuclideanSpace ℝ (Fin 3), (∀ a, ‖v a‖ = 1) →
    ∀ f : ℝ, f = 2 * (1 + ⟪v 0, v 1⟫_ℝ) * (1 + ⟪v 2, v 3⟫_ℝ) + 2 * (1 + ⟪v 0, v 3⟫_ℝ) * (1 + ⟪v 1, v 2⟫_ℝ)
        - (1 - ⟪v 0, v 2⟫_ℝ) * (1 - ⟪v 1, v 3⟫_ℝ) →
    (∀ ψ : Fin 4 → EuclideanSpace ℂ (Fin 2),
      (∀ a, (Matrix.of fun i j => ψ a i * conj (ψ a j)) = (1 / 2 : ℂ) •
        !![(1 + v a 2 : ℂ), v a 0 - v a 1 * Complex.I; v a 0 + v a 1 * Complex.I, 1 - v a 2]) →
      4 * ‖⟪ψ 0, ψ 1⟫_ℂ * ⟪ψ 2, ψ 3⟫_ℂ + ⟪ψ 0, ψ 3⟫_ℂ * ⟪ψ 2, ψ 1⟫_ℂ‖ ^ 2 = f) ∧
    0 ≤ f ∧
    (f = 0 ↔ ‖v 0 + v 1‖ * ‖v 2 + v 3‖ = ‖v 0 + v 3‖ * ‖v 1 + v 2‖ ∧
      ‖v 0 - v 2‖ * ‖v 1 - v 3‖ = 2 * (‖v 0 + v 1‖ * ‖v 2 + v 3‖)) := by
  intro v hv f hf
  refine ⟨fun ψ hψ => ?_, ineq v hv f hf⟩
  have e : ∀ a i j, ψ a i * conj (ψ a j) = ((1 / 2 : ℂ) •
        !![(1 + v a 2 : ℂ), v a 0 - v a 1 * Complex.I; v a 0 + v a 1 * Complex.I, 1 - v a 2]) i j :=
    fun a i j => by rw [← hψ a]; rfl
  have hs := spin (fun a => ψ a 0) (fun a => ψ a 1) (fun a => v a 0) (fun a => v a 1) (fun a => v a 2)
    (fun a => by rw [e a 0 0]; simp; ring)
    (fun a => by rw [e a 0 1]; simp; ring)
    (fun a => by rw [e a 1 0]; simp; ring)
    (fun a => by rw [e a 1 1]; simp; ring)
    (fun a => t_norm _ (hv a))
  simp only [t_innerC, ← Complex.normSq_eq_norm_sq]
  rw [hs, hf]
  simp only [t_innerR]

end MO449

theorem OMA.solution : type_of% @OMA.S_mo_449548.main := MO449.top
