import OMAStatements.S_mo_96347
import Mathlib

/-!
Proof idea. Entropy is additive over list concatenation, and scaling a list of positive weights by
`c > 0` gives `entropy (c • L) = c * entropy L - c * log c * sum L`. Induct on `n` using `sum = 1`.
-/

namespace OMA.P_mo_96347

open OMA.S_mo_96347

lemma entropy_append (L M : List ℝ) : entropy (L ++ M) = entropy L + entropy M := by
  induction L with
  | nil => simp [entropy]
  | cons x xs ih => simp only [List.cons_append, entropy, ih]; ring

lemma entropy_map (c : ℝ) (hc : 0 < c) (L : List ℝ) (hL : ∀ x ∈ L, 0 < x) :
    entropy (L.map (c * ·)) = c * entropy L - c * Real.log c * L.sum := by
  induction L with
  | nil => simp [entropy]
  | cons x xs ih =>
    have hx : 0 < x := hL x (by simp)
    have h := ih (fun y hy => hL y (by simp [hy]))
    simp only [List.map_cons, entropy, List.sum_cons, h]
    rw [Real.log_mul hc.ne' hx.ne']
    ring

lemma pos (p : ℝ) (hp : 0 < p) (hp' : p < 1) (n : ℕ) : ∀ x ∈ weights p n, 0 < x := by
  induction n with
  | zero => simp [weights]
  | succ n ih =>
    intro x hx
    simp only [weights, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact mul_pos (by linarith) (ih y hy)
    · exact mul_pos hp (ih y hy)

end OMA.P_mo_96347

open OMA.S_mo_96347 OMA.P_mo_96347 in
theorem OMA.solution : type_of% @OMA.S_mo_96347.main := by
  intro p hp hp' n
  induction n with
  | zero => simp [weights, entropy]
  | succ n ih =>
    obtain ⟨hs, he⟩ := ih
    have hq : 0 < 1 - p := by linarith
    refine ⟨?_, ?_⟩
    · rw [weights, List.sum_append, List.sum_map_mul_left, List.sum_map_mul_left, List.map_id', hs]; ring
    · rw [weights, entropy_append, entropy_map _ hq _ (pos p hp hp' n),
        entropy_map _ hp _ (pos p hp hp' n), hs, he]
      push_cast; ring