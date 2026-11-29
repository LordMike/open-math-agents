import OMAStatements.S_oeis_a280610
-- Credit: @LordMike. Shortened from the proof by @longling12.
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a280610.main) := fun H => by
  (have h := H.2 6 (by norm_num); revert h; decide +kernel)
