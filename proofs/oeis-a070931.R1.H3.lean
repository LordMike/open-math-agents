import OMAReductions.R_oeis_a070931_R1
import Mathlib

open OMA.S_oeis_a070931

theorem OMA.L {d m c n v : ℕ} (h : (c - 1) ^ d < m) (hx : (n : ℤ) ^ d - m = v) : c ^ d - m ≤ v := by
  have p := (@Nat.pow_le_pow_left c n · d)
  have q := (@Nat.pow_le_pow_left n (c - 1) · d)
  replace hx : n ^ d = v + m := mod_cast sub_eq_iff_eq_add.1 hx
  omega

theorem OMA.T {k c s : ℕ} (h1 : k ^ 2 ≤ c ^ 3) (h2 : (c - 1) ^ 3 < k ^ 2) (h3 : k ^ 3 ≤ s ^ 2)
    (h4 : (s - 1) ^ 2 < k ^ 3) : minCube k = c ^ 3 - k ^ 2 ∧ minSquare k = s ^ 2 - k ^ 3 :=
  ⟨IsLeast.csInf_eq ⟨⟨c, by simp [h1]⟩, fun v ⟨x, hx⟩ => by
    lift x to ℕ using (Odd.pow_nonneg_iff (n := 3) (by decide)).1 (by linarith [sq_nonneg (k : ℤ)])
    exact L h2 (mod_cast hx)⟩,
   IsLeast.csInf_eq ⟨⟨s, by simp [h3]⟩, fun v ⟨x, hx⟩ => L (n := x.natAbs) h4 (by simpa using hx)⟩⟩

theorem OMA.solution : OMA.R_oeis_a070931_R1.H3 := by
  intro k hk
  have : ∀ k < 121, k = 0 ∨ ∃ c < 26, (fun s => k ^ 2 ≤ c ^ 3 ∧ (c - 1) ^ 3 < k ^ 2 ∧ k ^ 3 ≤ s ^ 2 ∧
      (s - 1) ^ 2 < k ^ 3 ∧ (c ^ 3 - k ^ 2 = s ^ 2 - k ^ 3 ↔ k = 1 ∨ k = 64 ∨ k = 68 ∨ k = 120))
      ((k ^ 3 - 1).sqrt + 1) := by
    decide +kernel
  obtain rfl | ⟨c, -, h1, h2, h3, h4, h⟩ := this k hk
  · simp [P]
  · rw [P, (T h1 h2 h3 h4).1, (T h1 h2 h3 h4).2, h]
    omega
