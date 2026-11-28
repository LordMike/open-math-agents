import OMAReductions.R_Erdos207_erdos_207_R1
import Mathlib

namespace E207H2

open Finset

lemma xor_cancel (a b : ℕ) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

lemma xor_ne_zero {a b : ℕ} (h : a ≠ b) : a ^^^ b ≠ 0 := by
  intro h0
  apply h
  have := xor_cancel a b
  rw [h0, Nat.xor_zero] at this
  exact this

/-- The third point of the line through `x` and `y` in the binary projective space whose points
are the nonzero numbers below `2 ^ r`, point `x` standing for the number `x + 1`. -/
def third (r : ℕ) (x y : Fin (2 ^ r - 1)) : Fin (2 ^ r - 1) :=
  ⟨((x.val + 1) ^^^ (y.val + 1)) - 1, by
    have hx := x.isLt
    have hy := y.isLt
    have h : (x.val + 1) ^^^ (y.val + 1) < 2 ^ r :=
      Nat.xor_lt_two_pow (by omega) (by omega)
    omega⟩

lemma third_succ {r : ℕ} {x y : Fin (2 ^ r - 1)} (h : x ≠ y) :
    (third r x y).val + 1 = (x.val + 1) ^^^ (y.val + 1) := by
  have hne : x.val + 1 ≠ y.val + 1 := fun e => h (Fin.ext (by omega))
  have := xor_ne_zero hne
  simp only [third]
  omega

lemma third_comm {r : ℕ} (x y : Fin (2 ^ r - 1)) : third r x y = third r y x := by
  apply Fin.ext
  simp only [third, Nat.xor_comm]

lemma third_ne_left {r : ℕ} {x y : Fin (2 ^ r - 1)} (h : x ≠ y) : third r x y ≠ x := by
  intro e
  have h1 := third_succ h
  rw [e] at h1
  have h2 := xor_cancel (x.val + 1) (y.val + 1)
  rw [← h1, Nat.xor_self] at h2
  omega

lemma third_ne_right {r : ℕ} {x y : Fin (2 ^ r - 1)} (h : x ≠ y) : third r x y ≠ y := by
  rw [third_comm]
  exact third_ne_left (Ne.symm h)

lemma third_third {r : ℕ} {x y : Fin (2 ^ r - 1)} (h : x ≠ y) : third r x (third r x y) = y := by
  have h1 := third_succ h
  have h2 := third_succ (Ne.symm (third_ne_left h))
  apply Fin.ext
  have h3 : (third r x (third r x y)).val + 1 = y.val + 1 := by
    rw [h2, h1, xor_cancel]
  omega

/-- The line through `x` and `y`. -/
def blk (r : ℕ) (x y : Fin (2 ^ r - 1)) : Finset (Fin (2 ^ r - 1)) := {x, y, third r x y}

/-- All lines: a Steiner triple system on `2 ^ r - 1` points. -/
def lines (r : ℕ) : Finset (Finset (Fin (2 ^ r - 1))) :=
  ((univ : Finset (Fin (2 ^ r - 1) × Fin (2 ^ r - 1))).filter (fun p => p.1 ≠ p.2)).image
    (fun p => blk r p.1 p.2)

lemma blk_card {r : ℕ} {x y : Fin (2 ^ r - 1)} (h : x ≠ y) : (blk r x y).card = 3 :=
  Finset.card_eq_three.mpr ⟨x, y, third r x y, h, (third_ne_left h).symm,
    (third_ne_right h).symm, rfl⟩

lemma blk_eq {r : ℕ} {x y u w : Fin (2 ^ r - 1)} (h : x ≠ y) (hu : u ∈ blk r x y)
    (hw : w ∈ blk r x y) (huw : u ≠ w) : blk r u w = blk r x y := by
  have e1 : third r y x = third r x y := third_comm y x
  have e2 : third r x (third r x y) = y := third_third h
  have e3 : third r (third r x y) x = y := by rw [third_comm]; exact e2
  have e4 : third r y (third r x y) = x := by
    rw [third_comm x y]; exact third_third (Ne.symm h)
  have e5 : third r (third r x y) y = x := by rw [third_comm]; exact e4
  simp only [blk, mem_insert, mem_singleton] at hu hw
  rcases hu with h1 | h1 | h1 <;> rcases hw with h2 | h2 | h2 <;> rw [h1, h2] at huw ⊢ <;>
    first
    | exact absurd rfl huw
    | (simp only [blk, e1, e2, e3, e4, e5]; ext z; simp only [mem_insert, mem_singleton]; tauto)

lemma lines_design (r : ℕ) : (lines r).IsBlockDesign 2 3 := by
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [lines, mem_image, mem_filter, mem_univ, true_and] at he
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := he
    exact blk_card hxy
  · intro S hS
    obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hS
    refine ⟨blk r u w, ⟨?_, ?_⟩, ?_⟩
    · simp only [lines, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨(u, w), huw, rfl⟩
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      simp only [blk, mem_insert, mem_singleton]
      tauto
    · rintro e ⟨he, hsub⟩
      simp only [lines, mem_image, mem_filter, mem_univ, true_and] at he
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := he
      exact (blk_eq hxy (hsub (by simp)) (hsub (by simp)) huw).symm

/-- A Pasch configuration: four lines on six points. -/
lemma pasch (r : ℕ) (hr : 8 ≤ 2 ^ r) :
    ∃ E ⊆ lines r, E.card = 4 ∧ (E.biUnion id).card ≤ 6 := by
  let P : ℕ → Fin (2 ^ r - 1) := fun k => ⟨k % 7, by omega⟩
  have v : ∀ k, (P k).val = k % 7 := fun k => rfl
  have ne : ∀ a b, a < 7 → b < 7 → a ≠ b → P a ≠ P b := by
    intro a b ha hb hab e
    have := congrArg Fin.val e
    rw [v, v] at this
    omega
  have t01 : third r (P 0) (P 1) = P 2 := Fin.ext (by simp only [third, v]; decide)
  have t03 : third r (P 0) (P 3) = P 4 := Fin.ext (by simp only [third, v]; decide)
  have t14 : third r (P 1) (P 4) = P 6 := Fin.ext (by simp only [third, v]; decide)
  have t23 : third r (P 2) (P 3) = P 6 := Fin.ext (by simp only [third, v]; decide)
  have mem : ∀ a b, a < 7 → b < 7 → a ≠ b → blk r (P a) (P b) ∈ lines r := by
    intro a b ha hb hab
    simp only [lines, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨(P a, P b), ne a b ha hb hab, rfl⟩
  refine ⟨{blk r (P 0) (P 1), blk r (P 0) (P 3), blk r (P 1) (P 4), blk r (P 2) (P 3)}, ?_, ?_, ?_⟩
  · intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact mem 0 1 (by norm_num) (by norm_num) (by norm_num)
    · exact mem 0 3 (by norm_num) (by norm_num) (by norm_num)
    · exact mem 1 4 (by norm_num) (by norm_num) (by norm_num)
    · exact mem 2 3 (by norm_num) (by norm_num) (by norm_num)
  · simp only [blk, t01, t03, t14, t23]
    have nm : ∀ k a b c : ℕ, k % 7 ≠ a % 7 → k % 7 ≠ b % 7 → k % 7 ≠ c % 7 →
        P k ∉ ({P a, P b, P c} : Finset (Fin (2 ^ r - 1))) := by
      intro k a b c h1 h2 h3
      simp only [mem_insert, mem_singleton, not_or, Fin.ext_iff, v]
      exact ⟨h1, h2, h3⟩
    have sep : ∀ (k : ℕ) (A B : Finset (Fin (2 ^ r - 1))), P k ∈ A → P k ∉ B → A ≠ B := by
      intro k A B hA hB e
      exact hB (e ▸ hA)
    have d12 := sep 1 ({P 0, P 1, P 2}) ({P 0, P 3, P 4}) (by simp) (nm 1 0 3 4 (by norm_num) (by norm_num) (by norm_num))
    have d13 := sep 0 ({P 0, P 1, P 2}) ({P 1, P 4, P 6}) (by simp) (nm 0 1 4 6 (by norm_num) (by norm_num) (by norm_num))
    have d14 := sep 0 ({P 0, P 1, P 2}) ({P 2, P 3, P 6}) (by simp) (nm 0 2 3 6 (by norm_num) (by norm_num) (by norm_num))
    have d23 := sep 0 ({P 0, P 3, P 4}) ({P 1, P 4, P 6}) (by simp) (nm 0 1 4 6 (by norm_num) (by norm_num) (by norm_num))
    have d24 := sep 0 ({P 0, P 3, P 4}) ({P 2, P 3, P 6}) (by simp) (nm 0 2 3 6 (by norm_num) (by norm_num) (by norm_num))
    have d34 := sep 1 ({P 1, P 4, P 6}) ({P 2, P 3, P 6}) (by simp) (nm 1 2 3 6 (by norm_num) (by norm_num) (by norm_num))
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair d34]
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨d23, d24⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨d12, d13, d14⟩
  · have hsub : ({blk r (P 0) (P 1), blk r (P 0) (P 3), blk r (P 1) (P 4),
        blk r (P 2) (P 3)} : Finset (Finset (Fin (2 ^ r - 1)))).biUnion id ⊆
        {P 0, P 1, P 2, P 3, P 4, P 6} := by
      intro z hz
      simp only [mem_biUnion, mem_insert, mem_singleton, id] at hz
      obtain ⟨e, he, hze⟩ := hz
      rcases he with rfl | rfl | rfl | rfl <;>
        simp only [blk, t01, t03, t14, t23, mem_insert, mem_singleton] at hze <;>
        simp only [mem_insert, mem_singleton] <;> tauto
    exact (card_le_card hsub).trans card_le_six

lemma pow_mod_six (N : ℕ) : 2 ^ (N + 1) % 6 = 2 ∨ 2 ^ (N + 1) % 6 = 4 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [pow_succ]
    omega

theorem not_H2 : ¬ OMA.R_Erdos207_erdos_207_R1.H2 := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h 4 (by norm_num))
  have hbig : N + 3 < 2 ^ (N + 3) := Nat.lt_two_pow_self
  have h8 : 8 ≤ 2 ^ (N + 3) := by
    have : 2 ^ 3 ≤ 2 ^ (N + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have hmod : (2 ^ (N + 3) - 1) % 6 = 1 ∨ (2 ^ (N + 3) - 1) % 6 = 3 := by
    have h6 := pow_mod_six (N + 2)
    rw [show N + 2 + 1 = N + 3 by ring] at h6
    rcases h6 with h6 | h6 <;> omega
  obtain ⟨E, hE, hcard, hU⟩ := pasch (N + 3) h8
  have := hN (2 ^ (N + 3) - 1) (by omega) hmod (lines (N + 3)) (lines_design (N + 3)) E hE
    (by omega) (by omega)
  omega

end E207H2
