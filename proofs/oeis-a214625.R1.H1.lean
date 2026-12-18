import OMAReductions.R_oeis_a214625_R1

-- Credit: @LordMike. Shortened from the merged proof.

open OMA.S_oeis_a214625 in
theorem OMA.solution : OMA.R_oeis_a214625_R1.H1 := fun n h k =>
  ((by decide +kernel : ∀ n ≤ 100, 2 ≤ n → ∃ i < 20, fdCount (g^[i] n) = 1) n h k).imp fun _ => And.right
