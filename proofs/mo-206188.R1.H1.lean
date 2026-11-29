import OMAReductions.R_mo_206188_R1
import Mathlib
-- Credit: @LordMike

/-! For normal `H`, the quotient `G / H` has at most one subgroup of each order, so it is cyclic
(at most `φ d` elements of each order `d`, then `isCyclic_of_card_pow_eq_one_le`); a lift of a
generator works. -/

lemma mo206188_card_orderOf_le {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q]
    (hu : ∀ A B : Subgroup Q, Nat.card A = Nat.card B → A = B) (d : ℕ) :
    (Finset.univ.filter (fun a : Q => orderOf a = d)).card ≤ d.totient := by
  by_cases hne : (Finset.univ.filter (fun a : Q => orderOf a = d)).Nonempty
  · obtain ⟨a0, ha0⟩ := hne
    have hd0 : orderOf a0 = d := (Finset.mem_filter.1 ha0).2
    have hd : 0 < d := hd0 ▸ orderOf_pos a0
    calc (Finset.univ.filter (fun a : Q => orderOf a = d)).card
        ≤ (((Finset.range d).filter (fun k => d.Coprime k)).image (fun k => a0 ^ k)).card := by
          apply Finset.card_le_card
          intro a ha
          have had : orderOf a = d := (Finset.mem_filter.1 ha).2
          have hz : Subgroup.zpowers a = Subgroup.zpowers a0 :=
            hu _ _ (by rw [Nat.card_zpowers, Nat.card_zpowers, had, hd0])
          have hmem : a ∈ Subgroup.zpowers a0 := hz ▸ Subgroup.mem_zpowers a
          rw [mem_zpowers_iff_mem_range_orderOf, Finset.mem_image] at hmem
          obtain ⟨k, hk, rfl⟩ := hmem
          rw [hd0] at hk
          refine Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨hk, ?_⟩, rfl⟩
          have ho := orderOf_pow (n := k) a0
          rw [had, hd0] at ho
          have hg : 0 < Nat.gcd d k := Nat.gcd_pos_of_pos_left _ hd
          have : d / Nat.gcd d k = d := ho.symm
          rcases (Nat.div_eq_self).1 this with h | h
          · omega
          · exact h
      _ ≤ ((Finset.range d).filter (fun k => d.Coprime k)).card := Finset.card_image_le
      _ = d.totient := rfl
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact Nat.zero_le _

lemma mo206188_isCyclic {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q]
    (hu : ∀ A B : Subgroup Q, Nat.card A = Nat.card B → A = B) : IsCyclic Q := by
  apply isCyclic_of_card_pow_eq_one_le
  intro n hn
  rw [← sum_card_orderOf_eq_card_pow_eq_one hn.ne']
  calc ∑ m ∈ n.divisors, (Finset.univ.filter (fun a : Q => orderOf a = m)).card
      ≤ ∑ m ∈ n.divisors, m.totient :=
        Finset.sum_le_sum fun m _ => mo206188_card_orderOf_le hu m
    _ = n := Nat.sum_totient n

theorem OMA.solution : OMA.R_mo_206188_R1.H1 := by
  intro G _ _ H hN hK
  have hu : ∀ A B : Subgroup (G ⧸ H), Nat.card A = Nat.card B → A = B := by
    intro A B hAB
    have hs := QuotientGroup.mk'_surjective H
    apply Subgroup.comap_injective hs
    apply hK
    · intro x hx
      simp [Subgroup.mem_comap, (QuotientGroup.eq_one_iff x).2 hx]
    · intro x hx
      simp [Subgroup.mem_comap, (QuotientGroup.eq_one_iff x).2 hx]
    · have iA := Subgroup.index_comap_of_surjective (H := A) hs
      have iB := Subgroup.index_comap_of_surjective (H := B) hs
      have cA := A.card_mul_index
      have cB := B.card_mul_index
      have cA' := (A.comap (QuotientGroup.mk' H)).card_mul_index
      have cB' := (B.comap (QuotientGroup.mk' H)).card_mul_index
      have hQ : 0 < Nat.card (G ⧸ H) := Nat.card_pos
      have hG : 0 < Nat.card G := Nat.card_pos
      have hiA : A.index = B.index := by
        rw [hAB] at cA
        have hpos : 0 < Nat.card B := Nat.card_pos
        exact Nat.eq_of_mul_eq_mul_left hpos (cA.trans cB.symm)
      rw [iA] at cA'
      rw [iB] at cB'
      have hpos : 0 < A.index := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)
      rw [hiA] at cA'
      exact Nat.eq_of_mul_eq_mul_right (hiA ▸ hpos) (cA'.trans cB'.symm)
  classical
  have := Fintype.ofFinite (G ⧸ H)
  obtain ⟨q, hq⟩ := (mo206188_isCyclic hu).exists_generator
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
  refine ⟨g, eq_top_iff.2 fun y _ => ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hq (QuotientGroup.mk' H y))
  have h1 : (g ^ k)⁻¹ * y ∈ H := by
    rw [← QuotientGroup.eq]
    simpa [map_zpow] using hk
  have : y = g ^ k * ((g ^ k)⁻¹ * y) := by group
  rw [this]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers g k))
    (Subgroup.mem_sup_left h1)
