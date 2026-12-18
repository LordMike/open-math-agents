import OMAStatements.S_mo_306781

-- Credit: @LordMike. Shortened from the merged proof.
open OMA.S_mo_306781

private def g : (n k : ℕ) → List (Finset (Fin n))
  | 0, k => if k = 0 then [∅] else []
  | _ + 1, 0 => [∅]
  | n + 1, k + 1 => (g n (k + 1)).map (·.map Fin.castSuccEmb) ++
    ((g n k).map fun s => insert (Fin.last n) (s.map Fin.castSuccEmb)).reverse

theorem OMA.solution : type_of% @OMA.S_mo_306781.main := fun n hn k hk =>
  have ⟨b, c⟩ := (by decide +kernel : ∀ n ≤ 8, ∀ k ≤ n,
    Multiset.ofList (g n k) = (Finset.univ.powersetCard k).1 ∧ (g n k).IsChain fun s t => (s \ t).card = 1) n hn k hk
  ⟨g n k, Multiset.coe_nodup.1 (b ▸ Finset.nodup _), fun s => by rw [← Multiset.mem_coe, b]; simp, c⟩