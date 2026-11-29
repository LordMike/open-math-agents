import OMAReductions.R_Mandelbrot_MLC_general_exponent_R1
-- Credit: @LordMike

/-!
For n = 0 the orbit of 0 is 0, 1 + c, 1 + c, ..., which never escapes, so the multibrot set is
all of ℂ, an open subset of a locally connected space. For n = 1 the orbit is k * c, which
escapes exactly when c ≠ 0, so the set is {0}, which is discrete.
-/

namespace OMA.R1FCMandelL

open Filter Bornology Mandelbrot

lemma iter_zero_exp (c : ℂ) (k : ℕ) : (fun z : ℂ ↦ z ^ 0 + c)^[k + 1] 0 = 1 + c := by
  rw [Function.iterate_succ_apply']
  simp

lemma iter_one_exp (c : ℂ) (k : ℕ) : (fun z : ℂ ↦ z ^ 1 + c)^[k] 0 = k * c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    push_cast
    ring

lemma not_tendsto_of_eventually_eq {u : ℕ → ℂ} {a : ℂ} (h : ∀ᶠ k in atTop, u k = a) :
    ¬ Tendsto u atTop (cobounded ℂ) := by
  intro ht
  have h2 := (tendsto_norm_atTop_iff_cobounded.mpr ht).eventually (eventually_gt_atTop ‖a‖)
  obtain ⟨k, hk1, hk2⟩ := (h.and h2).exists
  rw [hk1] at hk2
  exact lt_irrefl _ hk2

lemma multibrot_zero : multibrotSet 0 = Set.univ := by
  ext c
  simp only [Set.mem_univ, iff_true]
  show ¬ Tendsto (fun k ↦ (fun z ↦ z ^ 0 + c)^[k] 0) atTop (cobounded ℂ)
  refine not_tendsto_of_eventually_eq (a := 1 + c) ((eventually_ge_atTop 1).mono fun k hk => ?_)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact iter_zero_exp c j

lemma multibrot_one : multibrotSet 1 = {0} := by
  ext c
  rw [Set.mem_singleton_iff]
  show ¬ Tendsto (fun k ↦ (fun z ↦ z ^ 1 + c)^[k] 0) atTop (cobounded ℂ) ↔ c = 0
  simp only [iter_one_exp]
  constructor
  · intro h
    by_contra hc
    apply h
    rw [← tendsto_norm_atTop_iff_cobounded]
    simp only [norm_mul, Complex.norm_natCast]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.mpr hc)
  · rintro rfl
    exact not_tendsto_of_eventually_eq (a := 0) (Eventually.of_forall fun k => by simp)

end OMA.R1FCMandelL

open Mandelbrot in
theorem OMA.solution : OMA.R_Mandelbrot_MLC_general_exponent_R1.H1 := by
  intro n hn
  interval_cases n
  · rw [OMA.R1FCMandelL.multibrot_zero]
    exact isOpen_univ.locallyConnectedSpace
  · rw [OMA.R1FCMandelL.multibrot_one]
    infer_instance
