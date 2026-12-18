import OMAReductions.R_oeis_a175019_R1
import Mathlib

-- Credit: @LordMike. Shortened from the merged proof: half i = u iff i has one of three
-- shapes (i + 2u = u^2 + 3 + 4j with j < u, i = (u+1)^2 + 4j with j ≤ u, i = u(u+4)),
-- uniform in the parity of u, so no square roots or mod-4 case tables are needed.

open OMA.S_oeis_a175019

def P (i u j : ℕ) :=
  j < u ∧ i + 2 * u = u ^ 2 + 3 + 4 * j ∨ j ≤ u ∧ i = (u + 1) ^ 2 + 4 * j ∨ i = u * (u + 4)

theorem F (i : ℕ) : ∀ u j, P i u j → half i = u := by
  induction i using Nat.strong_induction_on with | _ i ih
  have key : ∀ {w} k a m ja jm, i = k + 2 → m + 2 * a = k + 1 → P k a ja → P m w jm →
      half i = w + 1 := by
    rintro w k a m ja jm rfl h pa pm
    rw [half, ih k (by omega) a ja pa, show k + 2 - (2 * a + 1) = m by omega,
      ih m (by omega) w jm pm]
  rintro (_ | w) j (⟨h, e⟩ | ⟨h, e⟩ | e)
  · omega
  · obtain rfl : i = 1 := by omega
    simp [half]
  · obtain rfl : i = 0 := by omega
    simp [half]
  · obtain h | rfl := Nat.lt_succ_iff_lt_or_eq.1 h
    · obtain ⟨x, rfl⟩ : ∃ x, w = x + 1 := ⟨w - 1, by omega⟩
      exact key ((x+1)^2+4*j) x (x^2+2+4*j) j j (by linarith) (by ring)
        (.inr (.inl ⟨by omega, rfl⟩)) (.inl ⟨h, by ring⟩)
    · exact key (j*(j+4)) j ((j+1)^2) 0 0 (by linarith) (by ring) (.inr (.inr rfl))
        (.inr (.inl ⟨by omega, rfl⟩))
  · rcases j with _ | j
    · exact key (w^2+4*w+2) (w+1) ((w+1)^2) w 0 (by linarith) (by ring)
        (.inl ⟨by omega, by ring⟩) (.inr (.inl ⟨by omega, rfl⟩))
    · exact key (w^2+4*w+6+4*j) (w+3) ((w+1)^2+4*j) j j (by linarith) (by ring)
        (.inl ⟨by omega, by ring⟩) (.inr (.inl ⟨by omega, rfl⟩))
  · exact key (w^2+6*w+3) (w+2) (w*(w+4)) w 0 (by linarith) (by ring)
      (.inl ⟨by omega, by ring⟩) (.inr (.inr rfl))

theorem T : ∀ i, ∃ u j, P i u j
  | 0 => ⟨0, 0, .inr (.inr rfl)⟩
  | 1 => ⟨0, 0, .inr (.inl ⟨le_rfl, rfl⟩)⟩
  | 2 => ⟨1, 0, .inl ⟨one_pos, rfl⟩⟩
  | 3 => ⟨2, 0, .inl ⟨two_pos, rfl⟩⟩
  | i + 4 => by
    obtain ⟨u, j, ⟨h, e⟩ | ⟨h, e⟩ | e⟩ := T i
    · by_cases h' : j + 1 < u
      · exact ⟨u, j + 1, .inl ⟨h', by omega⟩⟩
      · obtain rfl : u = j + 1 := by omega
        exact ⟨j + 3, 0, .inl ⟨by omega, by linarith⟩⟩
    · by_cases h' : j < u
      · exact ⟨u, j + 1, .inr (.inl ⟨h', by omega⟩)⟩
      · obtain rfl : u = j := by omega
        exact ⟨u + 1, 0, .inr (.inr (by linarith))⟩
    · exact ⟨u + 1, 0, .inr (.inl ⟨by omega, by linarith⟩)⟩
theorem OMA.solution : OMA.R_oeis_a175019_R1.H3 := fun n => by
  refine ⟨?_, fun i hi => ?_⟩
  · show 2 * half _ + 1 = _
    rw [F _ n n (.inr (.inl ⟨le_rfl, Nat.sub_eq_of_eq_add (by ring)⟩))]
  · obtain ⟨u, j, h⟩ := T i
    obtain rfl : u = n := by
      have := F i u j h
      have : 2 * half i + 1 = 2 * n + 1 := hi
      omega
    apply Nat.le_sub_of_add_le
    rcases h with ⟨_, _⟩ | ⟨_, _⟩ | _ <;> linarith
