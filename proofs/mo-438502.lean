import OMAStatements.S_mo_438502
import Mathlib

-- Credit: @LordMike. Shortened from the merged proof.
-- Source: https://mathoverflow.net/questions/438502

open OMA.S_mo_438502 Matrix

abbrev S := SpecialLinearGroup (Fin 2) ℤ

abbrev M := Matrix (Fin 2) (Fin 2) ℤ

def U : S := ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩

def L : S := ⟨!![1, 0; -1, 1], by simp [det_fin_two]⟩

def rho : B3 →* S := PresentedGroup.toGroup (f := ![U, L]) (by
  rintro _ rfl
  simp
  decide)

def E : B3 →* Multiplicative ℤ := PresentedGroup.toGroup (f := fun _ => .ofAdd 1) (by
  rintro _ rfl
  simp)

def T (x : B3) : ℤ := trace (rho x : M)

theorem Tc (g x : B3) : T (g * x * g⁻¹) = T x := by
  simp [T, trace_mul_cycle, adjugate_mul]

theorem N (x : ℤ) : x ^ 2 % 8 ≠ 5 ∧ x ^ 2 % 3 ≠ 2 := by
  mod_cases h : x % 24 <;> have := (h.pow 2).eq <;> omega

theorem K (G : S) : ∃ p r : ℤ, (p ^ 2 % 8 ≠ 5 ∧ r ^ 2 % 3 ≠ 2) ∧ ∀ u w z,
    trace ((G : M) * !![1, u; 0, 1] * adjugate (G : M) * !![5, w; z, 5]) = 10 + u * (z * p ^ 2 - w * r ^ 2) := by
  refine ⟨G 0 0, G 1 0, ⟨(N _).1, (N _).2⟩, fun u w z => ?_⟩
  have h := G.2
  rw [det_fin_two] at h
  simp [adjugate_fin_two, trace_fin_two, mul_apply, Fin.sum_univ_two]
  linear_combination 10 * h

theorem OMA.solution : type_of% @OMA.S_mo_438502.main := by
  rintro ⟨c, ⟨g, a, ha, rfl⟩, h, a', ha', hc⟩
  have r1 : (rho s1 : M) = !![1, 1; 0, 1] := by simp [rho, s1, PresentedGroup.toGroup.of, U]
  have r2 : (rho s2 : M) = !![1, 0; -1, 1] := by simp [rho, s2, PresentedGroup.toGroup.of, L]
  have t : T 1 = 2 ∧ T (s1 * s2) = 1 ∧ T (s1⁻¹ * s2⁻¹) = 1 ∧ T (s1 * s2⁻¹) = 3 := by
    simp [T, r1, r2, adjugate_fin_two_of, trace_fin_two]
  have hB : (rho (s1 * s2⁻¹ * s1 * s2⁻¹ * s1) : M) = !![5, 8; 3, 5] := by
    simp [r1, r2, adjugate_fin_two_of]
  have hE := congrArg (fun x => (E x).toAdd) hc
  generalize s1 * s2⁻¹ * s1 * s2⁻¹ * s1 = b at hc hB
  have h1 : T (g * a * g⁻¹ * b) = T a' := by rw [hc, Tc]
  have h2 : T (h * a' * h⁻¹ * b⁻¹) = T a := by rw [← hc, mul_inv_cancel_right, Tc]
  obtain ⟨p, r, _, k⟩ := K (rho g)
  obtain ⟨p', r', _, k'⟩ := K (rho h)
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [E, s1, s2, PresentedGroup.toGroup.of] at hE <;> try omega
  all_goals
    simp only [t] at h1 h2
    simp [T, r1, hB, adjugate_fin_two_of, k, k'] at h1 h2 <;> omega