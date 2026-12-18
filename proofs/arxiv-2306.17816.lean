import OMAStatements.S_arxiv_2306_17816

-- Credit: @LordMike. Shortened from the merged proof.
open OMA.S_arxiv_2306_17816 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_17816.main := by
  intro T S H n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  match n with
  | 0 => simp
  | 1 => grind [H.tOne, H.sOne, tRegion, sRegion, quarterSquare, halfSquare]
  | 2 =>
    intro i hi h q
    have := H.tTwoZero h q
    have := H.tTwoOne h q
    have := H.sTwoOne h q
    have := H.sZero 1 h q
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals constructor <;> intro t <;> simp_all [tRegion, sRegion, quarterSquare, halfSquare] <;> omega
  | k + 3 =>
    have hT : ∀ i < k + 3, ∀ h q, T (k + 3) i h q → tRegion (k + 3) i h q := by
      intro i
      induction i with
      | zero =>
        intro _ h q t
        have := (ih _ (by omega) _ (by omega) h q).2 (H.tZero (k + 1) h q (by omega) t)
        grind [tRegion, sRegion, quarterSquare, halfSquare]
      | succ i ihi =>
        intro hi h q t
        rcases H.tStep (k + 1) i h q (by omega) (by omega) t with a | ⟨l, a⟩ | ⟨rfl, _, _, a⟩ <;>
        [have := ihi (by omega) _ _ a; have := (ih _ (by omega) _ l _ _).1 a;
          have := (ih _ (by omega) _ (by omega) _ _).1 a] <;>
        grind [tRegion, sRegion, quarterSquare, halfSquare]
    refine fun i hi h q => ⟨hT i hi h q, ?_⟩
    induction i generalizing h q with
    | zero =>
      intro s
      have := hT _ (by omega) h q (H.sZero (k + 2) h q s)
      grind [tRegion, sRegion, quarterSquare, halfSquare]
    | succ i ihi =>
      intro s
      rcases H.sStep (k + 1) i h q (by omega) (by omega) s with a | ⟨l, a⟩ | ⟨rfl, _, _, a⟩ <;>
      [have := ihi (by omega) _ _ a; have := (ih _ (by omega) _ (by omega) _ _).2 a;
        have := (ih _ (by omega) _ (by omega) _ _).2 a] <;>
      grind [tRegion, sRegion, quarterSquare, halfSquare]