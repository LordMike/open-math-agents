import OMAReductions.R_mo_75585_R1
import Mathlib
-- Credit: @LordMike

/-! If the union `U` of `F` has at most `n` points, counting `k`-subsets forces `|U| = n` and
`F` to be all `k`-subsets of `U`; the generated family is then every subset of `U` of size at
least `k`, counted level by level. -/

lemma mo75585_choose_lt {m n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hm : m < n) :
    m.choose k < n.choose k := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Nat.choose_succ_succ']
  have h1 : m.choose (k' + 1) ≤ n'.choose (k' + 1) := Nat.choose_le_choose _ (by omega)
  have h2 : 0 < n'.choose k' := Nat.choose_pos (by omega)
  omega

lemma mo75585_gen_eq (k : ℕ) (hk : 1 ≤ k) (U : Finset ℕ) :
    OMA.S_mo_75585.gen (Finset.powersetCard k U) = U.powerset.filter (fun S => k ≤ S.card) := by
  ext S
  simp only [OMA.S_mo_75585.gen, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨G, ⟨hG, hne⟩, rfl⟩
    obtain ⟨A, hA⟩ := hne
    have hAk := Finset.mem_powersetCard.1 (hG hA)
    refine ⟨Finset.sup_le fun B hB => (Finset.mem_powersetCard.1 (hG hB)).1, ?_⟩
    rw [← hAk.2]
    exact Finset.card_le_card (Finset.le_sup (f := id) hA)
  · rintro ⟨hSU, hkS⟩
    refine ⟨Finset.powersetCard k S, ⟨Finset.powersetCard_mono hSU,
      Finset.powersetCard_nonempty.2 hkS⟩, ?_⟩
    apply le_antisymm
    · exact Finset.sup_le fun B hB => (Finset.mem_powersetCard.1 hB).1
    · intro x hx
      obtain ⟨T, hxT, hTS, hTk⟩ := Finset.exists_subsuperset_card_eq
        (Finset.singleton_subset_iff.2 hx) (by simpa using hk) hkS
      exact Finset.le_sup (f := id) (Finset.mem_powersetCard.2 ⟨hTS, hTk⟩)
        (hxT (Finset.mem_singleton_self x))

lemma mo75585_card_filter (k : ℕ) (U : Finset ℕ) :
    (U.powerset.filter (fun S => k ≤ S.card)).card =
      ∑ j ∈ Finset.Icc k U.card, U.card.choose j := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.Icc k U.card)]
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' := (Finset.mem_Icc.1 hj).1
    rw [← Finset.card_powersetCard, Finset.powersetCard_eq_filter, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro S _
    constructor <;> intro h <;> omega
  · intro S hS
    have h1 : S ∈ U.powerset.filter (fun S => k ≤ S.card) := hS
    rw [Finset.mem_filter, Finset.mem_powerset] at h1
    exact Finset.mem_Icc.2 ⟨h1.2, Finset.card_le_card h1.1⟩

theorem OMA.solution : OMA.R_mo_75585_R1.H1 := by
  intro n k hk hkn F hF hA hU
  set U := F.sup id with hUdef
  have hsub : F ⊆ Finset.powersetCard k U := fun A hAF =>
    Finset.mem_powersetCard.2 ⟨Finset.le_sup (f := id) hAF, hA A hAF⟩
  have hle : n.choose k ≤ U.card.choose k := by
    rw [← hF, ← Finset.card_powersetCard]; exact Finset.card_le_card hsub
  have hUn : U.card = n := by
    by_contra hne
    have := mo75585_choose_lt hk hkn (lt_of_le_of_ne hU hne)
    omega
  have hFeq : F = Finset.powersetCard k U :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_powersetCard, hUn, hF])
  have hgen : (OMA.S_mo_75585.gen F).card = ∑ j ∈ Finset.Icc k n, n.choose j := by
    rw [hFeq, mo75585_gen_eq k hk U, mo75585_card_filter, hUn]
  exact ⟨hgen.ge, ⟨fun _ => ⟨U, hUn, hFeq⟩, fun _ => hgen⟩⟩
