import OMAReductions.R_mo_478508_R1
import Mathlib
-- Credit: @LordMike. Shortened from the merged proof (same 2-cochain and the same integer identities).

open OMA.S_mo_478508

theorem t : (1 : ZMod 3) + 1 = 2 ∧ (1 : ZMod 3) + 2 = 0 ∧ (2 : ZMod 3) + 1 = 0 ∧ (2 : ZMod 3) + 2 = 1 ∧
    (1 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 1 ∧ (0 : ZMod 3) ≠ 1 ∧
    (0 : ZMod 3) ≠ 2 ∧ (1 : ZMod 3) ≠ 2 := by decide

theorem L (d : ZMod 3 → ZMod 3 → ZMod 3 → ℝ) (hd : IsCocycle3 d) (y z : ℤ) (hy : d 1 1 1 = y)
    (hz : d 2 2 2 = z) : ∃ ν : ZMod 3 → ZMod 3 → ℝ, ∀ a b c, ∃ z : ℤ, d a b c = cob2 ν a b c + z := by
  have T : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  obtain ⟨e0, h0⟩ := hd 0 0 0 0
  obtain ⟨e3, h3⟩ := hd 0 0 1 0
  obtain ⟨e4, h4⟩ := hd 0 0 1 1
  obtain ⟨e5, h5⟩ := hd 0 0 1 2
  obtain ⟨e6, h6⟩ := hd 0 0 2 0
  obtain ⟨e7, h7⟩ := hd 0 0 2 1
  obtain ⟨e8, h8⟩ := hd 0 0 2 2
  obtain ⟨e28, h28⟩ := hd 1 0 0 1
  obtain ⟨e29, h29⟩ := hd 1 0 0 2
  obtain ⟨e36, h36⟩ := hd 1 1 0 0
  obtain ⟨e37, h37⟩ := hd 1 1 0 1
  obtain ⟨e38, h38⟩ := hd 1 1 0 2
  obtain ⟨e39, h39⟩ := hd 1 1 1 0
  obtain ⟨e40, h40⟩ := hd 1 1 1 1
  obtain ⟨e41, h41⟩ := hd 1 1 1 2
  obtain ⟨e42, h42⟩ := hd 1 1 2 0
  obtain ⟨e43, h43⟩ := hd 1 1 2 1
  obtain ⟨e45, h45⟩ := hd 1 2 0 0
  obtain ⟨e49, h49⟩ := hd 1 2 1 1
  obtain ⟨e50, h50⟩ := hd 1 2 1 2
  obtain ⟨e53, h53⟩ := hd 1 2 2 2
  refine ⟨fun x y =>
    if x = 0 ∧ y = 0 then d 1 0 1 - d 0 0 1 else
    if x = 0 ∧ y = 1 then d 1 0 1 else
    if x = 0 ∧ y = 2 then d 1 0 2 else
    if x = 2 ∧ y = 0 then d 1 0 2 + d 2 1 2 + d 2 2 2 else
    if x = 2 ∧ y = 1 then d 2 2 2 else
    if x = 2 ∧ y = 2 then d 1 0 2 + d 1 2 2 else 0, fun a b c => ?_⟩
  simp only [t, zero_add, add_zero] at *
  rcases T a with rfl | rfl | rfl <;> rcases T b with rfl | rfl | rfl <;>
    rcases T c with rfl | rfl | rfl <;>
  simp only [cob2, t, zero_add, add_zero, and_self, and_true, and_false, ↓reduceIte]
  · exact ⟨e0, by linarith⟩
  · exact ⟨0, by push_cast; linarith⟩
  · exact ⟨-e28+e29, by push_cast; linarith⟩
  · exact ⟨e3, by linarith⟩
  · exact ⟨e4-e28+e29, by push_cast; linarith⟩
  · exact ⟨e0+e5, by push_cast; linarith⟩
  · exact ⟨e6, by linarith⟩
  · exact ⟨e0+e7+e28-e29, by push_cast; linarith⟩
  · exact ⟨e8+e28-e29, by push_cast; linarith⟩
  · exact ⟨e28, by linarith⟩
  · exact ⟨0, by push_cast; linarith⟩
  · exact ⟨0, by push_cast; linarith⟩
  · exact ⟨e4+2*e8+e28-e29+e40-e41+e49+2*e53-(y+z), by push_cast; linarith⟩
  · exact ⟨-2*e0+2*e4-e5+3*e8+2*e28-e29-e36+2*e40-e41-e45+2*e49-e50+3*e53-2*(y+z), by push_cast; linarith⟩
  · exact ⟨2*e0-e4+e5-e8-e28+e36-e40+e41+e45-e49+e50-e53+(y+z), by push_cast; linarith⟩
  · exact ⟨e0-e4-2*e8-2*e28+e29+e36-e40+e41+e45-e49-2*e53+(y+z), by push_cast; linarith⟩
  · exact ⟨2*e0-e4+e5-2*e8-2*e28+e29+e36-e40+e41+e45-e49+e50-2*e53+(y+z), by push_cast; linarith⟩
  · exact ⟨0, by push_cast; linarith⟩
  · exact ⟨e4+2*e8+2*e28-e29-e36+e40-e41+e49+2*e53-(y+z), by push_cast; linarith⟩
  · exact ⟨e4+2*e8+e28-e29-e37+e40-e41+e49+2*e53-(y+z), by push_cast; linarith⟩
  · exact ⟨e4+2*e8+e28-e29-e38+e40-e41+e49+2*e53-(y+z), by push_cast; linarith⟩
  · exact ⟨e0-e28+e36-e39+e45, by push_cast; linarith⟩
  · exact ⟨-2*e0+2*e4-e5+2*e8+e28-e36+e40-e41-e45+2*e49-e50+2*e53-(y+z), by push_cast; linarith⟩
  · exact ⟨0, by push_cast; linarith⟩
  · exact ⟨e0-e4-2*e8-e28+e29+e36-e40+e41-e42+e45-e49-2*e53+(y+z), by push_cast; linarith⟩
  · exact ⟨4*e0-3*e4+2*e5-5*e8-4*e28+2*e29+2*e36-3*e40+3*e41-e43+2*e45-3*e49+2*e50-5*e53+3*(y+z), by push_cast; linarith⟩
  · exact ⟨0, by push_cast; linarith⟩

theorem OMA.solution : OMA.R_mo_478508_R1.H1 :=
  ⟨{(1, 1, 1), (2, 2, 2)}, by decide, fun φ ψ hφ hψ hS =>
    let ⟨y, hy⟩ := hS (1, 1, 1) (by simp)
    let ⟨z, hz⟩ := hS (2, 2, 2) (by simp)
    L (fun a b c => φ a b c - ψ a b c) (fun a b c d =>
      let ⟨p, hp⟩ := hφ a b c d
      let ⟨q, hq⟩ := hψ a b c d
      ⟨p - q, by push_cast; linarith⟩) y z hy hz⟩

