import OMAReductions.R_Green75_green_75_variants_exists_constant_R1
-- Credit: @LordMike

/-!
For a collinear set, the line through the two given points has no point of X strictly on either
side, so both side counts are 0 and the imbalance is 0. Take C = 0.
-/

open scoped Finset in
open Green75 in
theorem OMA.solution : OMA.R_Green75_green_75_variants_exists_constant_R1.H1 := by
  refine ⟨0, fun X _ hc => ?_⟩
  obtain ⟨p, hp, q, hq, hpq, hall⟩ := hc
  refine ⟨p, hp, q, hq, hpq, ?_⟩
  have hl : leftCount X p q = 0 := by
    unfold leftCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    rw [hall x hx]
    exact lt_irrefl _
  have hr : rightCount X p q = 0 := by
    unfold rightCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    rw [hall x hx]
    exact lt_irrefl _
  simp [imbalance, hl, hr]
