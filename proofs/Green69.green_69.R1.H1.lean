import OMAReductions.R_Green69_green_69_R1
-- Credit: @LordMike

/-!
If k ≤ 2, a pair (x, y) with a third point z of A on the line xy gives a collinear subset
{z, x, y} of A with three points, which AtMostOnLine k forbids. So numPairsWithThird A = 0, the
hypothesis δ * #A ^ 2 ≤ 0 forces #A = 0, and S = ∅ works with c = 1 (the empty set lies on the
zero set of the constant polynomial 1).
-/

open scoped Finset in
open Green69 in
theorem OMA.solution : OMA.R_Green69_green_69_R1.H1 := by
  intro k hk δ hδ
  refine ⟨1, one_pos, fun A hA hpairs => ?_⟩
  have h0 : numPairsWithThird A = 0 := by
    classical
    unfold numPairsWithThird
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hprop
    obtain ⟨hne, z, hz, hzx, hzy, hzl⟩ := hprop
    rw [Finset.mem_product] at hp
    have hcol : Collinear ℝ (({z, p.1, p.2} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
      rw [Finset.coe_insert, Finset.coe_pair]
      exact collinear_insert_of_mem_affineSpan_pair hzl
    have hsub : ({z, p.1, p.2} : Finset (ℝ × ℝ)) ⊆ A := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hz
      · exact hp.1
      · exact hp.2
    have hcard := hA _ hsub hcol
    rw [Finset.card_insert_of_notMem (by simp [hzx, hzy]), Finset.card_pair hne] at hcard
    omega
  rw [h0, Nat.cast_zero] at hpairs
  have hsq : (#A : ℝ) ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hδ) (sq_nonneg _)
  have hA0 : (#A : ℝ) = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hsq
  refine ⟨∅, Finset.empty_subset _, by simp [hA0], ?_⟩
  exact ⟨1, one_ne_zero, by simp, fun a ha => by simp at ha⟩
