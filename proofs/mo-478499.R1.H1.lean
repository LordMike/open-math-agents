import OMAReductions.R_mo_478499_R1
import Mathlib
-- Credit: @LordMike

/-! For a `p`-group the class function is the regular character (built as a permutation
representation on `Fin |G| → ℂ`); for `p ∤ |G|` it is the trivial character. -/

/-- The left regular representation on `Fin N → ℂ`, through an enumeration of `G`, has the
regular character. -/
lemma mo478499_reg (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    ∃ ρ : Representation ℂ G (Fin (Fintype.card G) → ℂ),
      ∀ y : G, ρ.character y = if y = 1 then (Fintype.card G : ℂ) else 0 := by
  refine ⟨
    { toFun := fun y => LinearMap.funLeft ℂ ℂ
        (fun i => Fintype.equivFin G (y⁻¹ * (Fintype.equivFin G).symm i))
      map_one' := by
        ext v i
        simp [LinearMap.funLeft]
      map_mul' := fun y z => by
        ext v i
        simp [LinearMap.funLeft, mul_assoc] }, fun y => ?_⟩
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ _),
    Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.funLeft_apply]
  have hfix : ∀ i : Fin (Fintype.card G),
      (Fintype.equivFin G (y⁻¹ * (Fintype.equivFin G).symm i) = i) ↔ y = 1 := by
    intro i
    rw [← Equiv.eq_symm_apply, mul_eq_right, inv_eq_one]
  by_cases hy : y = 1
  · simp only [hy, if_true]
    simp
  · simp only [hy, if_false]
    apply Finset.sum_eq_zero
    intro i _
    rw [Pi.single_apply, if_neg]
    intro h
    exact hy ((hfix i).1 h)

theorem OMA.solution : OMA.R_mo_478499_R1.H1 := by
  intro G _ _ p hp h
  have := Fact.mk hp
  classical
  rcases h with hP | hnd
  · obtain ⟨ρ, hρ⟩ := mo478499_reg G
    refine ⟨Fintype.card G, ρ, fun y => ?_⟩
    rw [hρ, OMA.S_mo_478499.centralizerCount]
    by_cases hy : y = 1
    · subst hy
      simp only [if_true, orderOf_one, Nat.dvd_one, hp.ne_one, if_false]
      have : Nat.card {x : G // Commute x 1 ∧ ∃ k : ℕ, orderOf x = p ^ k} = Nat.card G :=
        Nat.card_congr (Equiv.subtypeUnivEquiv fun x =>
          ⟨Commute.one_right x, IsPGroup.iff_orderOf.1 hP x⟩)
      rw [this, Nat.card_eq_fintype_card]
    · obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.1 hP y
      have hk0 : k ≠ 0 := by
        rintro rfl
        exact hy (orderOf_eq_one_iff.1 (by simpa using hk))
      have hdvd : p ∣ orderOf y := by
        rw [hk]; exact dvd_pow_self p hk0
      simp [hy, hdvd]
  · refine ⟨1, 1, fun y => ?_⟩
    have hdy : ¬ p ∣ orderOf y := fun h => hnd (h.trans orderOf_dvd_card)
    rw [OMA.S_mo_478499.centralizerCount, if_neg hdy, Representation.character]
    have hone : Nat.card {x : G // Commute x y ∧ ∃ k : ℕ, orderOf x = p ^ k} = 1 := by
      rw [Nat.card_eq_one_iff_exists]
      refine ⟨⟨1, Commute.one_left y, 0, by simp⟩, ?_⟩
      rintro ⟨x, -, k, hk⟩
      have hk0 : k = 0 := by
        by_contra hk0
        exact hnd ((dvd_pow_self p hk0).trans (hk ▸ orderOf_dvd_card))
      subst hk0
      ext
      exact orderOf_eq_one_iff.1 (by simpa using hk)
    rw [hone]
    simp
