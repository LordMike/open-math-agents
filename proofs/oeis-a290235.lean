import OMAStatements.S_oeis_a290235

namespace OMA.S_oeis_a290235

open PowerSeries Finset

def G (t d : ℕ) : Bool := decide (t = 0 ∧ d = 0 ∨ 0 < t ∧ (t < d ∨ (t + d) % 2 = 0))

theorem K (t d m : ℕ) (h : m = 4 * (G t (d + 1)).toNat ∧ d = 0 ∨
    0 < d ∧ m = 3 * (G t (d + 1)).toNat + (G t (d - 1)).toNat ∨
    1 < d ∧ m = 2 * (G t (d + 1)).toNat + 2 * (G t (d - 1)).toNat) :
    Nat.testBit 773 ((G t d).toNat + 2 * m) = G (t + 1) d := by
  have a : G t d = true ↔ _ := decide_eq_true_iff
  have b : G t (d + 1) = true ↔ _ := decide_eq_true_iff
  have c : G t (d - 1) = true ↔ _ := decide_eq_true_iff
  have e : G (t + 1) d = true ↔ _ := decide_eq_true_iff
  generalize G t d = p, G t (d + 1) = q, G t (d - 1) = r, G (t + 1) d = s at *
  obtain ⟨rfl, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ := h <;> cases p <;> cases q <;> cases r <;> cases s <;>
    simp [Nat.testBit] at * <;> omega

theorem S (t : ℕ) : ∀ x y : ℤ, state t x y = G t (x.natAbs + y.natAbs) := by
  induction t with
  | zero => simp [state, G]
  | succ t ih =>
    intro x y
    have F : (fun d e f g h : ℕ =>
        (e = d + 1 ∧ f = d + 1 ∨ 0 < d ∧ (e = d - 1 ∧ f = d + 1 ∨ e = d + 1 ∧ f = d - 1)) ∧
        (g = d + 1 ∧ h = d + 1 ∨ 0 < d ∧ (g = d - 1 ∧ h = d + 1 ∨ g = d + 1 ∧ h = d - 1)) ∧
        (e ≠ f ∨ g ≠ h ∨ d = 0) ∧ (e = f ∨ g = h ∨ 1 < d))
        (x.natAbs + y.natAbs) ((x - 1).natAbs + y.natAbs) ((x + 1).natAbs + y.natAbs)
        (x.natAbs + (y - 1).natAbs) (x.natAbs + (y + 1).natAbs) := by
      dsimp only
      omega
    simp only [state, ih]
    generalize x.natAbs + y.natAbs = d, (x - 1).natAbs + y.natAbs = e, (x + 1).natAbs + y.natAbs = f,
      x.natAbs + (y - 1).natAbs = g, x.natAbs + (y + 1).natAbs = h at *
    obtain ⟨⟨rfl, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, ⟨rfl, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, _, _⟩ := F <;>
      exact K _ _ _ (by omega)
theorem H (n : ℕ) : ∀ c, ∑ k ∈ range (n + 1), (if c ≤ k then (2 : ℤ) ^ (n - k) else 0) = 2 ^ (n + 1 - c) - 1 := by
  induction n with
  | zero => rintro (_ | c) <;> simp
  | succ n ih =>
    rintro (_ | c)
    · have := ih 0
      simp_all [sum_range_succ']
      ring
    · have := ih c
      simp_all [sum_range_succ']

theorem A (n c : ℕ) (h : ∀ k < n + 1, state n k k = true ↔ c ≤ k) : (a n : ℤ) = 2 ^ (n + 1 - c) - 1 := by
  rw [← H, a]
  push_cast
  exact sum_congr rfl fun k hk => if_congr (h k (mem_range.1 hk)) rfl rfl

theorem ce (n : ℕ) (h : n % 2 = 0) : (a n : ℤ) = 2 ^ (n + 1) - 1 :=
  A n 0 fun k hk => by simp [S, G]; omega

theorem co (n : ℕ) (h : n % 2 = 1) : (a n : ℤ) = 2 ^ ((n + 1) / 2) - 1 := by
  have := A n ((n + 1) / 2) fun k hk => by simp [S, G]; omega
  rwa [show n + 1 - (n + 1) / 2 = (n + 1) / 2 by omega] at this

theorem E (n p : ℕ) (h : n = 2 * p) : (a n : ℤ) = 2 ^ (2 * p + 1) - 1 := by
  subst h
  exact ce _ (by omega)

theorem O (n p : ℕ) (h : n = 2 * p + 1) : (a n : ℤ) = 2 ^ (p + 1) - 1 := by
  subst h
  have := co (2 * p + 1) (by omega)
  rwa [show (2 * p + 1 + 1) / 2 = p + 1 by omega] at this

theorem rc (n : ℕ) (hn : 4 < n) :
    (a n : ℤ) = a (n - 1) + 6 * a (n - 2) - 6 * a (n - 3) - 8 * a (n - 4) + 8 * a (n - 5) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  show (a (m + 5) : ℤ) = a (m + 4) + 6 * a (m + 3) - 6 * a (m + 2) - 8 * a (m + 1) + 8 * a m
  obtain ⟨p, rfl | rfl⟩ := m.even_or_odd'
  · linear_combination O (2 * p + 5) (p + 2) (by omega) - E (2 * p + 4) (p + 2) (by omega) -
      6 * O (2 * p + 3) (p + 1) (by omega) + 6 * E (2 * p + 2) (p + 1) (by omega) +
      8 * O (2 * p + 1) p rfl - 8 * E (2 * p) p rfl
  · linear_combination E (2 * p + 1 + 5) (p + 3) (by omega) - O (2 * p + 1 + 4) (p + 2) (by omega) -
      6 * E (2 * p + 1 + 3) (p + 2) (by omega) + 6 * O (2 * p + 1 + 2) (p + 1) (by omega) +
      8 * E (2 * p + 1 + 1) (p + 1) (by omega) - 8 * O (2 * p + 1) p rfl

theorem gf : mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2)) =
    1 - 4 * X ^ 3 := by
  set A : PowerSeries ℤ := mk (fun n => (a n : ℤ)) with hA
  have c4 : (C (4 : ℤ) : PowerSeries ℤ) = 4 := map_ofNat C 4
  have c6 : (C (6 : ℤ) : PowerSeries ℤ) = 6 := map_ofNat C 6
  have c8 : (C (8 : ℤ) : PowerSeries ℤ) = 8 := map_ofNat C 8
  have hD : A * ((1 - X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2)) =
      A - A * X ^ 1 - C 6 * (A * X ^ 2) + C 6 * (A * X ^ 3) + C 8 * (A * X ^ 4) -
        C 8 * (A * X ^ 5) := by
    rw [c6, c8]; ring
  have hN : (1 - 4 * X ^ 3 : PowerSeries ℤ) = 1 - X ^ 3 * C 4 := by rw [c4]; ring
  rw [hD, hN]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', hA, coeff_mk,
    coeff_one, coeff_X_pow]
  have v : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 7 ∧ a 3 = 3 ∧ a 4 = 31 := by decide +kernel
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n <;> simp [v]
  · have r := rc n (by omega)
    simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
      show 4 ≤ n by omega, show 5 ≤ n by omega, if_true, show n ≠ 0 by omega,
      show n ≠ 3 by omega, if_false]
    linear_combination r

end OMA.S_oeis_a290235

open OMA.S_oeis_a290235 in
theorem OMA.solution : type_of% @OMA.S_oeis_a290235.main :=
  ⟨gf, ce, co, rc⟩
