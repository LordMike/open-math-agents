import OMAReductions.R_oeis_a175019_R1
import Mathlib

-- Credit: @LordMike. Shortened from the merged proof (one classification lemma replaces three case analyses).

open OMA.S_oeis_a175019 Nat Finset


def c (i : ℕ) : ℕ :=
  let k := i / 4
  if i % 4 = 0 then
    if k = 0 then 0
    else
      let m := sqrt (k + 1)
      if k + 1 = m * m then 2 * m - 2 else 2 * m - 1
  else if i % 4 = 1 then
    if k = 0 then 0
    else
      let m := (sqrt (4 * (k + 1) + 1) - 1) / 2
      if k + 1 = m * (m + 1) then 2 * m - 1 else 2 * m
  else if i % 4 = 2 then
    2 * sqrt k + 1
  else
    2 * ((sqrt (4 * k + 1) + 1) / 2)

lemma sb {x m : ℕ} (h1 : m * m ≤ x) (h2 : x < (m + 1) * (m + 1)) :
    sqrt x = m := by
  have hle : m ≤ sqrt x := Nat.le_sqrt.2 h1
  have hlt : sqrt x < m + 1 := sqrt_lt.2 h2
  omega

lemma c2 {k m : ℕ} (h1 : m * m ≤ k) (h2 : k < (m + 1) * (m + 1)) :
    c (4 * k + 2) = 2 * m + 1 := by
  unfold c
  simp only [show (4 * k + 2) / 4 = k by omega, show (4 * k + 2) % 4 = 2 by omega,
    show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, ↓reduceIte]
  rw [sb h1 h2]

lemma c3 {k m : ℕ} (h1 : (m + 1) * m ≤ k) (h2 : k < (m + 1) * (m + 2)) :
    c (4 * k + 3) = 2 * m + 2 := by
  unfold c
  simp only [show (4 * k + 3) / 4 = k by omega, show (4 * k + 3) % 4 = 3 by omega,
    show ¬ (3 = 0) by omega, show ¬ (3 = 1) by omega, show ¬ (3 = 2) by omega, ↓reduceIte]
  have hlo : (2 * m + 1) * (2 * m + 1) ≤ 4 * k + 1 := by nlinarith
  have hhi : 4 * k + 1 < (2 * m + 3) * (2 * m + 3) := by nlinarith
  have hs1 : 2 * m + 1 ≤ sqrt (4 * k + 1) := Nat.le_sqrt.2 hlo
  have hs2 : sqrt (4 * k + 1) < 2 * m + 3 := sqrt_lt.2 hhi
  omega

lemma c0 (m : ℕ) :
    c (4 * (m * m + 4 * m + 3)) = 2 * m + 2 := by
  unfold c
  simp only [show 4 * (m * m + 4 * m + 3) / 4 = m * m + 4 * m + 3 by omega,
    show 4 * (m * m + 4 * m + 3) % 4 = 0 by omega, ↓reduceIte,
    show ¬ (m * m + 4 * m + 3 = 0) by omega]
  rw [show m * m + 4 * m + 3 + 1 = (m + 2) * (m + 2) by ring,
    sqrt_eq (m + 2), if_pos rfl]
  omega

lemma d0 {k m : ℕ} (h1 : (m + 1) * (m + 1) ≤ k)
    (h2 : k + 1 < (m + 2) * (m + 2)) :
    c (4 * k) = 2 * m + 1 := by
  unfold c
  have hpos : 1 ≤ k := by nlinarith
  simp only [show 4 * k / 4 = k by omega, show 4 * k % 4 = 0 by omega, ↓reduceIte,
    show ¬ (k = 0) by omega]
  have hs : sqrt (k + 1) = m + 1 := sb (by omega) h2
  rw [hs, if_neg (by omega)]
  omega

lemma c1 (m : ℕ) :
    c (4 * (m * m + 3 * m + 1) + 1) = 2 * m + 1 := by
  unfold c
  simp only [show (4 * (m * m + 3 * m + 1) + 1) / 4 = m * m + 3 * m + 1 by omega,
    show (4 * (m * m + 3 * m + 1) + 1) % 4 = 1 by omega,
    show ¬ (1 = 0) by omega, ↓reduceIte,
    show ¬ (m * m + 3 * m + 1 = 0) by omega]
  have hsq : 4 * (m * m + 3 * m + 1 + 1) + 1 = (2 * m + 3) * (2 * m + 3) := by ring
  rw [hsq, sqrt_eq (2 * m + 3), show (2 * m + 3 - 1) / 2 = m + 1 by omega,
    if_pos (by ring)]
  omega

lemma d1 {k m : ℕ} (h1 : (m + 1) * (m + 2) ≤ k)
    (h2 : k + 1 < (m + 2) * (m + 3)) :
    c (4 * k + 1) = 2 * m + 2 := by
  unfold c
  have hpos : 1 ≤ k := by nlinarith
  simp only [show (4 * k + 1) / 4 = k by omega, show (4 * k + 1) % 4 = 1 by omega,
    show ¬ (1 = 0) by omega, ↓reduceIte, show ¬ (k = 0) by omega]
  have hlo : (2 * m + 3) * (2 * m + 3) ≤ 4 * (k + 1) + 1 := by nlinarith
  have hhi : 4 * (k + 1) + 1 < (2 * m + 5) * (2 * m + 5) := by nlinarith
  have hs1 : 2 * m + 3 ≤ sqrt (4 * (k + 1) + 1) := Nat.le_sqrt.2 hlo
  have hs2 : sqrt (4 * (k + 1) + 1) < 2 * m + 5 := sqrt_lt.2 hhi
  have hm_eq : (sqrt (4 * (k + 1) + 1) - 1) / 2 = m + 1 := by omega
  rw [hm_eq, if_neg (by nlinarith)]
  omega

lemma sm0 (k : ℕ) (hk : 1 ≤ k) :
    c (4 * k + 2 - (2 * c (4 * k) + 1)) + 1 = c (4 * k + 2) ∧
    4 * k + 2 - (2 * c (4 * k) + 1) < 4 * k + 2 := by
  have hr1 : 1 ≤ sqrt (k + 1) := Nat.le_sqrt.2 (by omega)
  have hlo : sqrt (k + 1) * sqrt (k + 1) ≤ k + 1 := sqrt_le (k + 1)
  have hhi : k + 1 < (sqrt (k + 1) + 1) * (sqrt (k + 1) + 1) := Nat.lt_succ_sqrt (k + 1)
  by_cases heq : k + 1 = sqrt (k + 1) * sqrt (k + 1)
  · have hr2 : 2 ≤ sqrt (k + 1) := by nlinarith
    obtain ⟨m, hrm⟩ : ∃ m, sqrt (k + 1) = m + 2 := ⟨sqrt (k + 1) - 2, by omega⟩
    rw [hrm] at heq
    have hk_eq : k = m * m + 4 * m + 3 := by nlinarith
    rw [hk_eq, c0 m]
    have hj : 4 * (m * m + 4 * m + 3) + 2 - (2 * (2 * m + 2) + 1) =
        4 * ((m + 1) * (m + 2)) + 1 := Nat.sub_eq_of_eq_add (by ring)
    rw [hj, d1 (m := m) le_rfl (by nlinarith),
      c2 (m := m + 1) (by nlinarith) (by nlinarith)]
    constructor <;> omega
  · obtain ⟨m, hrm⟩ : ∃ m, sqrt (k + 1) = m + 1 := ⟨sqrt (k + 1) - 1, by omega⟩
    rw [hrm] at hlo hhi heq
    have hge : (m + 1) * (m + 1) ≤ k := by omega
    obtain ⟨d, hd_eq⟩ : ∃ d, k = (m + 1) * (m + 1) + d := ⟨k - (m + 1) * (m + 1), by omega⟩
    have hd : d ≤ 2 * m + 1 := by nlinarith
    rw [hd_eq, d0 (m := m) (by omega) (by nlinarith)]
    have hj : 4 * ((m + 1) * (m + 1) + d) + 2 - (2 * (2 * m + 1) + 1) =
        4 * ((m + 1) * m + d) + 3 := Nat.sub_eq_of_eq_add (by ring)
    rw [hj, c3 (m := m) (by nlinarith) (by nlinarith),
      c2 (m := m + 1) (by nlinarith) (by nlinarith)]
    constructor <;> nlinarith

lemma sm1 (k : ℕ) (hk : 1 ≤ k) :
    c (4 * k + 3 - (2 * c (4 * k + 1) + 1)) + 1 = c (4 * k + 3) ∧
    4 * k + 3 - (2 * c (4 * k + 1) + 1) < 4 * k + 3 := by
  have hs1 := sqrt_le (4 * (k + 1) + 1)
  have hs2 := Nat.lt_succ_sqrt (4 * (k + 1) + 1)
  have hsq2 : 2 ≤ sqrt (4 * (k + 1) + 1) := Nat.le_sqrt.2 (by omega)
  let r := (sqrt (4 * (k + 1) + 1) - 1) / 2
  have hlo : r * (r + 1) ≤ k + 1 := by
    have : 2 * r + 1 ≤ sqrt (4 * (k + 1) + 1) := by omega
    nlinarith
  have hhi : k + 1 < (r + 1) * (r + 2) := by
    have : sqrt (4 * (k + 1) + 1) + 1 ≤ 2 * r + 3 := by omega
    nlinarith
  have hr1 : 1 ≤ r := by
    by_contra h
    have hr0 : r = 0 := by omega
    rw [hr0] at hhi
    omega
  obtain ⟨m, hrm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [hrm] at hlo hhi
  by_cases heq : k + 1 = (m + 1) * (m + 2)
  · have hk_eq : k = m * m + 3 * m + 1 := by nlinarith
    rw [hk_eq, c1 m]
    have hj : 4 * (m * m + 3 * m + 1) + 3 - (2 * (2 * m + 1) + 1) =
        4 * ((m + 1) * (m + 1)) := Nat.sub_eq_of_eq_add (by ring)
    rw [hj, d0 (m := m) le_rfl (by nlinarith),
      c3 (m := m) (by nlinarith) (by nlinarith)]
    constructor <;> nlinarith
  · have hlo' : (m + 1) * (m + 2) ≤ k + 1 := by simpa [Nat.add_assoc] using hlo
    have hge : (m + 1) * (m + 2) ≤ k := by omega
    obtain ⟨d, hd_eq⟩ : ∃ d, k = (m + 1) * (m + 2) + d := ⟨k - (m + 1) * (m + 2), by omega⟩
    have hd : d ≤ 2 * m + 2 := by nlinarith
    rw [hd_eq, d1 (m := m) (by omega) (by nlinarith)]
    have hj : 4 * ((m + 1) * (m + 2) + d) + 3 - (2 * (2 * m + 2) + 1) =
        4 * ((m + 1) * (m + 1) + d) + 2 := Nat.sub_eq_of_eq_add (by ring)
    rw [hj, c2 (m := m + 1) (by nlinarith) (by nlinarith),
      c3 (m := m + 1) (by nlinarith) (by nlinarith)]
    constructor <;> nlinarith

lemma sm2 (k : ℕ) (hk : 1 ≤ k) :
    c (4 * k + 4 - (2 * c (4 * k + 2) + 1)) + 1 = c (4 * (k + 1)) ∧
    4 * k + 4 - (2 * c (4 * k + 2) + 1) < 4 * k + 4 := by
  have hr1 : 1 ≤ sqrt k := Nat.le_sqrt.2 hk
  have hlo : sqrt k * sqrt k ≤ k := sqrt_le k
  have hhi : k < (sqrt k + 1) * (sqrt k + 1) := Nat.lt_succ_sqrt k
  obtain ⟨m, hrm⟩ : ∃ m, sqrt k = m + 1 := ⟨sqrt k - 1, by omega⟩
  rw [hrm] at hlo hhi
  obtain ⟨d, hd_eq⟩ : ∃ d, k = (m + 1) * (m + 1) + d := ⟨k - (m + 1) * (m + 1), by omega⟩
  have hd : d ≤ 2 * m + 2 := by nlinarith
  rw [hd_eq, c2 (m := m + 1) (by omega) (by nlinarith)]
  have hj : 4 * ((m + 1) * (m + 1) + d) + 4 - (2 * (2 * (m + 1) + 1) + 1) =
      4 * (m * m + m + d) + 1 := Nat.sub_eq_of_eq_add (by ring)
  rw [hj]
  refine ⟨?_, by nlinarith⟩
  by_cases hd1 : d = 2 * m + 1
  · subst hd1
    have hL : m * m + m + (2 * m + 1) = m * m + 3 * m + 1 := by ring
    have hR : (m + 1) * (m + 1) + (2 * m + 1) + 1 = m * m + 4 * m + 3 := by ring
    rw [hL, hR, c1 m, c0 m]
  · by_cases hd2 : d = 2 * m + 2
    · subst hd2
      have hL : m * m + m + (2 * m + 2) = (m + 1) * (m + 2) := by ring
      have hR : (m + 1) * (m + 1) + (2 * m + 2) + 1 = (m + 2) * (m + 2) := by ring
      rw [hL, hR, d1 (m := m) le_rfl (by nlinarith),
        d0 (m := m + 1) le_rfl (by nlinarith)]
      omega
    · have hd_le : d ≤ 2 * m := by omega
      rw [d0 (m := m) (by nlinarith) (by nlinarith)]
      cases m with
      | zero =>
        have : d = 0 := by omega
        subst this
        decide
      | succ m' =>
        rw [d1 (m := m') (by nlinarith) (by nlinarith)]
        omega

lemma sm3 (k : ℕ) (hk : 1 ≤ k) :
    c (4 * k + 5 - (2 * c (4 * k + 3) + 1)) + 1 = c (4 * (k + 1) + 1) ∧
    4 * k + 5 - (2 * c (4 * k + 3) + 1) < 4 * k + 5 := by
  have hs1 := sqrt_le (4 * k + 1)
  have hs2 := Nat.lt_succ_sqrt (4 * k + 1)
  have hsq2 : 2 ≤ sqrt (4 * k + 1) := Nat.le_sqrt.2 (by omega)
  let r := (sqrt (4 * k + 1) + 1) / 2
  have hr1 : 1 ≤ r := by omega
  obtain ⟨m, hrm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hlo : (m + 1) * m ≤ k := by
    have : 2 * m + 1 ≤ sqrt (4 * k + 1) := by omega
    nlinarith
  have hhi : k < (m + 1) * (m + 2) := by
    have : sqrt (4 * k + 1) + 1 ≤ 2 * m + 3 := by omega
    nlinarith
  obtain ⟨d, hd_eq⟩ : ∃ d, k = (m + 1) * m + d := ⟨k - (m + 1) * m, by omega⟩
  have hd : d ≤ 2 * m + 1 := by nlinarith
  rw [hd_eq, c3 (m := m) (by omega) (by nlinarith)]
  have hj : 4 * ((m + 1) * m + d) + 5 - (2 * (2 * m + 2) + 1) = 4 * (m * m + d) :=
    Nat.sub_eq_of_eq_add (by ring)
  rw [hj]
  refine ⟨?_, by nlinarith⟩
  by_cases hd1 : d = 2 * m
  · subst hd1
    cases m with
    | zero => omega
    | succ m' =>
      have hL : (m' + 1) * (m' + 1) + 2 * (m' + 1) = m' * m' + 4 * m' + 3 := by ring
      have hR : (m' + 1 + 1) * (m' + 1) + 2 * (m' + 1) + 1 = (m' + 1) * (m' + 1) + 3 * (m' + 1) + 1 := by ring
      rw [hL, hR, c0 m', c1 (m' + 1)]
      omega
  · by_cases hd2 : d = 2 * m + 1
    · subst hd2
      have hL : m * m + (2 * m + 1) = (m + 1) * (m + 1) := by ring
      have hR : (m + 1) * m + (2 * m + 1) + 1 = (m + 1) * (m + 2) := by ring
      rw [hL, hR, d0 (m := m) le_rfl (by nlinarith),
        d1 (m := m) le_rfl (by nlinarith)]
    · cases m with
      | zero => omega
      | succ m' =>
        have hd_le : d ≤ 2 * m' + 1 := by omega
        rw [d0 (m := m') (by nlinarith) (by nlinarith),
          d1 (m := m') (by nlinarith) (by nlinarith)]

lemma hs : ∀ n < 6, half n = c n := by
  have h0 : half 0 = 0 := by rw [half]
  have h1 : half 1 = 0 := by rw [half]
  have h2 : half 2 = 1 := by rw [half]; simp [h0, h1]
  have h3 : half 3 = 2 := by rw [half]; simp [h1, h2]
  have h4 : half 4 = 1 := by rw [half]; simp [h2, h1]
  have h5 : half 5 = 1 := by rw [half]; simp [h3, h0]
  intro n hn
  interval_cases n
  · rw [h0]; simp [c]
  · rw [h1]; simp [c]
  · rw [h2]; exact (c2 (k := 0) (m := 0) le_rfl (by omega)).symm
  · rw [h3]; exact (c3 (k := 0) (m := 0) le_rfl (by omega)).symm
  · rw [h4]; exact (d0 (k := 1) (m := 0) le_rfl (by omega)).symm
  · rw [h5]; exact (c1 0).symm

lemma hc (n : ℕ) : half n = c n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 6
    · exact hs n hsmall
    · obtain ⟨i, rfl⟩ : ∃ i, n = i + 2 := ⟨n - 2, by omega⟩
      have hi4 : 4 ≤ i := by omega
      have hrec : half (i + 2) = half (i + 2 - (2 * half i + 1)) + 1 := by
        rw [half]
      rw [hrec, ih i (by omega)]
      obtain ⟨k, hk1, hmod⟩ :
          ∃ k, 1 ≤ k ∧ (i = 4 * k ∨ i = 4 * k + 1 ∨ i = 4 * k + 2 ∨ i = 4 * k + 3) :=
        ⟨i / 4, by omega, by omega⟩
      rcases hmod with rfl | rfl | rfl | rfl
      · obtain ⟨heq, hlt⟩ := sm0 k hk1
        rw [ih _ hlt, heq]
      · obtain ⟨heq, hlt⟩ := sm1 k hk1
        have h1 : 4 * k + 1 + 2 = 4 * k + 3 := by omega
        rw [h1, ih _ (by omega), heq]
      · obtain ⟨heq, hlt⟩ := sm2 k hk1
        have h1 : 4 * k + 2 + 2 = 4 * k + 4 := by omega
        have h2 : 4 * k + 4 = 4 * (k + 1) := by omega
        rw [h1, ih _ (by omega), heq, h2]
      · obtain ⟨heq, hlt⟩ := sm3 k hk1
        have h1 : 4 * k + 3 + 2 = 4 * k + 5 := by omega
        have h2 : 4 * k + 5 = 4 * (k + 1) + 1 := by omega
        rw [h1, ih _ (by omega), heq, h2]

lemma mp {n i : ℕ} : i ∈ positions n ↔ c i = n := by
  change a i = 2 * n + 1 ↔ c i = n
  rw [a, hc]
  omega

lemma cls (i : ℕ) : (i = 0 ∨ i = 1) ∧ c i = 0 ∨ ∃ m,
    c i = 2 * m + 1 ∧
      ((∃ k, i = 4 * k + 2 ∧ m * m ≤ k ∧ k < (m + 1) * (m + 1)) ∨
      (∃ k, i = 4 * k ∧ (m + 1) * (m + 1) ≤ k ∧ k + 1 < (m + 2) * (m + 2)) ∨
      i = 4 * (m * m + 3 * m + 1) + 1) ∨
    c i = 2 * m + 2 ∧
      ((∃ k, i = 4 * k + 3 ∧ (m + 1) * m ≤ k ∧ k < (m + 1) * (m + 2)) ∨
      i = 4 * (m * m + 4 * m + 3) ∨
      (∃ k, i = 4 * k + 1 ∧ (m + 1) * (m + 2) ≤ k ∧ k + 1 < (m + 2) * (m + 3))) := by
  obtain ⟨k, rfl | rfl | rfl | rfl⟩ :
      ∃ k, i = 4 * k ∨ i = 4 * k + 1 ∨ i = 4 * k + 2 ∨ i = 4 * k + 3 := ⟨i / 4, by omega⟩
  · by_cases hk : k = 0
    · subst hk; simp [c]
    right
    have hr1 : 1 ≤ sqrt (k + 1) := Nat.le_sqrt.2 (by omega)
    have hlo := sqrt_le (k + 1)
    have hhi := Nat.lt_succ_sqrt (k + 1)
    obtain ⟨r, hrm⟩ : ∃ r, sqrt (k + 1) = r + 1 := ⟨sqrt (k + 1) - 1, by omega⟩
    rw [hrm] at hlo hhi
    by_cases heq : k + 1 = (r + 1) * (r + 1)
    · obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by rcases r with _ | r <;> omega⟩
      rw [show k = m * m + 4 * m + 3 by nlinarith]
      exact ⟨m, .inr ⟨c0 m, .inr (.inl rfl)⟩⟩
    · have a : (r + 1) * (r + 1) ≤ k := by omega
      exact ⟨r, .inl ⟨d0 a hhi, .inr (.inl ⟨k, rfl, a, hhi⟩)⟩⟩
  · by_cases hk : k = 0
    · subst hk; simp [c]
    right
    have hs1 := sqrt_le (4 * (k + 1) + 1)
    have hs2 := Nat.lt_succ_sqrt (4 * (k + 1) + 1)
    have hsq2 : 2 ≤ sqrt (4 * (k + 1) + 1) := Nat.le_sqrt.2 (by omega)
    let q := (sqrt (4 * (k + 1) + 1) - 1) / 2
    have hlo : q * (q + 1) ≤ k + 1 := by
      have : 2 * q + 1 ≤ sqrt (4 * (k + 1) + 1) := by omega
      nlinarith
    have hhi : k + 1 < (q + 1) * (q + 2) := by
      have : sqrt (4 * (k + 1) + 1) + 1 ≤ 2 * q + 3 := by omega
      nlinarith
    have hq1 : 1 ≤ q := by
      have hk1 : 1 ≤ k := by omega
      by_contra h0
      have hq0 : q = 0 := by omega
      nlinarith
    obtain ⟨r, hrm⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [hrm] at hlo hhi
    by_cases heq : k + 1 = (r + 1) * (r + 2)
    · rw [show k = r * r + 3 * r + 1 by nlinarith]
      exact ⟨r, .inl ⟨c1 r, .inr (.inr rfl)⟩⟩
    · have hlo' : (r + 1) * (r + 2) ≤ k + 1 := by simpa [Nat.add_assoc] using hlo
      have hhi' : k + 1 < (r + 2) * (r + 3) := by simpa [Nat.add_assoc] using hhi
      have a : (r + 1) * (r + 2) ≤ k := by omega
      exact ⟨r, .inr ⟨d1 a hhi', .inr (.inr ⟨k, rfl, a, hhi'⟩)⟩⟩
  · exact .inr ⟨k.sqrt, .inl ⟨c2 (sqrt_le k) (Nat.lt_succ_sqrt k),
      .inl ⟨k, rfl, sqrt_le k, Nat.lt_succ_sqrt k⟩⟩⟩
  · have hs1 := sqrt_le (4 * k + 1)
    have hs2 := Nat.lt_succ_sqrt (4 * k + 1)
    let q := (sqrt (4 * k + 1) + 1) / 2
    have hq1 : 1 ≤ q := by
      have : 1 ≤ sqrt (4 * k + 1) := Nat.le_sqrt.2 (by omega)
      omega
    obtain ⟨r, hrm⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    have hlo : (r + 1) * r ≤ k := by
      have : 2 * r + 1 ≤ sqrt (4 * k + 1) := by omega
      nlinarith
    have hhi : k < (r + 1) * (r + 2) := by
      have : sqrt (4 * k + 1) + 1 ≤ 2 * r + 3 := by omega
      nlinarith
    exact .inr ⟨r, .inr ⟨c3 hlo hhi, .inl ⟨k, rfl, hlo, hhi⟩⟩⟩

lemma z0 (i : ℕ) : c i = 0 ↔ i = 0 ∨ i = 1 := by
  constructor
  · intro h
    rcases cls i with ⟨e, _⟩ | ⟨r, ⟨e, _⟩ | ⟨e, _⟩⟩ <;> first | exact e | omega
  · rintro (rfl | rfl) <;> simp [c]

lemma zo (m i : ℕ) :
    c i = 2 * m + 1 ↔
      (∃ k, i = 4 * k + 2 ∧ m * m ≤ k ∧ k < (m + 1) * (m + 1)) ∨
      (∃ k, i = 4 * k ∧ (m + 1) * (m + 1) ≤ k ∧ k + 1 < (m + 2) * (m + 2)) ∨
      i = 4 * (m * m + 3 * m + 1) + 1 := by
  constructor
  · intro h
    rcases cls i with ⟨_, e⟩ | ⟨r, ⟨e, p⟩ | ⟨e, p⟩⟩ <;>
      first | omega | (obtain rfl : r = m := by omega
                       exact p)
  · rintro (⟨k, rfl, h1, h2⟩ | ⟨k, rfl, h1, h2⟩ | rfl)
    · exact c2 h1 h2
    · exact d0 h1 h2
    · exact c1 m

lemma ze (m i : ℕ) :
    c i = 2 * m + 2 ↔
      (∃ k, i = 4 * k + 3 ∧ (m + 1) * m ≤ k ∧ k < (m + 1) * (m + 2)) ∨
      i = 4 * (m * m + 4 * m + 3) ∨
      (∃ k, i = 4 * k + 1 ∧ (m + 1) * (m + 2) ≤ k ∧ k + 1 < (m + 2) * (m + 3)) := by
  constructor
  · intro h
    rcases cls i with ⟨_, e⟩ | ⟨r, ⟨e, p⟩ | ⟨e, p⟩⟩ <;>
      first | omega | (obtain rfl : r = m := by omega
                       exact p)
  · rintro (⟨k, rfl, h1, h2⟩ | rfl | ⟨k, rfl, h1, h2⟩)
    · exact c3 h1 h2
    · exact c0 m
    · exact d1 h1 h2


theorem OMA.solution : OMA.R_oeis_a175019_R1.H2 := by
  intro n
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · cases m with
    | zero =>
      have hset : positions 0 = (({0, 1} : Finset ℕ) : Set ℕ) := by
        ext i
        rw [mp, z0]
        simp
      rw [hset, Set.encard_coe_eq_coe_finsetCard]
      norm_num
    | succ m' =>
      have hn_eq : m' + 1 + (m' + 1) = 2 * m' + 2 := by omega
      rw [hn_eq]
      let A : Finset ℕ :=
        (Finset.Ico ((m' + 1) * m') ((m' + 1) * (m' + 2))).image (fun k => 4 * k + 3)
      let B : Finset ℕ := {4 * (m' * m' + 4 * m' + 3)}
      let C : Finset ℕ :=
        (Finset.Ico ((m' + 1) * (m' + 2)) ((m' + 2) * (m' + 3) - 1)).image (fun k => 4 * k + 1)
      have hset : positions (2 * m' + 2) = ((A ∪ B ∪ C : Finset ℕ) : Set ℕ) := by
        ext i
        rw [mp, ze]
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, A, B, C, Finset.mem_image,
          Finset.mem_Ico, Finset.mem_singleton]
        constructor
        · rintro (⟨k, rfl, h1, h2⟩ | rfl | ⟨k, rfl, h1, h2⟩)
          · exact Or.inl (Or.inl ⟨k, ⟨h1, h2⟩, rfl⟩)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨k, ⟨h1, by omega⟩, rfl⟩
        · rintro ((⟨k, ⟨h1, h2⟩, rfl⟩ | rfl) | ⟨k, ⟨h1, h2⟩, rfl⟩)
          · exact Or.inl ⟨k, rfl, h1, h2⟩
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨k, rfl, h1, by omega⟩)
      have hAB : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        simp only [A, B, Finset.mem_image, Finset.mem_singleton] at hxA hxB
        rcases hxA with ⟨k, _, rfl⟩
        omega
      have hABC : Disjoint (A ∪ B) C := by
        rw [Finset.disjoint_left]
        intro x hxAB hxC
        simp only [A, B, C, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hxAB hxC
        rcases hxC with ⟨k, _, rfl⟩
        rcases hxAB with ⟨j, _, hj⟩ | hj <;> omega
      have hcardA : A.card = 2 * m' + 2 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Nat.card_Ico]
        have : (m' + 1) * (m' + 2) - (m' + 1) * m' = 2 * m' + 2 := Nat.sub_eq_of_eq_add (by ring)
        exact this
      have hcardB : B.card = 1 := Finset.card_singleton _
      have hcardC : C.card = 2 * m' + 3 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Nat.card_Ico]
        have h1 : (m' + 2) * (m' + 3) - 1 = (m' + 1) * (m' + 2) + (2 * m' + 3) :=
          Nat.sub_eq_of_eq_add (by ring)
        omega
      rw [hset, Set.encard_coe_eq_coe_finsetCard,
        Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB,
        hcardA, hcardB, hcardC]
      congr 1
      omega
  · let A : Finset ℕ := (Finset.Ico (m * m) ((m + 1) * (m + 1))).image (fun k => 4 * k + 2)
    let B : Finset ℕ :=
      (Finset.Ico ((m + 1) * (m + 1)) ((m + 2) * (m + 2) - 1)).image (fun k => 4 * k)
    let C : Finset ℕ := {4 * (m * m + 3 * m + 1) + 1}
    have hset : positions (2 * m + 1) = ((A ∪ B ∪ C : Finset ℕ) : Set ℕ) := by
      ext i
      rw [mp, zo]
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, A, B, C, Finset.mem_image,
        Finset.mem_Ico, Finset.mem_singleton]
      constructor
      · rintro (⟨k, rfl, h1, h2⟩ | ⟨k, rfl, h1, h2⟩ | rfl)
        · exact Or.inl (Or.inl ⟨k, ⟨h1, h2⟩, rfl⟩)
        · exact Or.inl (Or.inr ⟨k, ⟨h1, by omega⟩, rfl⟩)
        · exact Or.inr rfl
      · rintro ((⟨k, ⟨h1, h2⟩, rfl⟩ | ⟨k, ⟨h1, h2⟩, rfl⟩) | rfl)
        · exact Or.inl ⟨k, rfl, h1, h2⟩
        · exact Or.inr (Or.inl ⟨k, rfl, h1, by omega⟩)
        · exact Or.inr (Or.inr rfl)
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [A, B, Finset.mem_image] at hxA hxB
      rcases hxA with ⟨k, _, rfl⟩
      rcases hxB with ⟨j, _, hj⟩
      omega
    have hABC : Disjoint (A ∪ B) C := by
      rw [Finset.disjoint_left]
      intro x hxAB hxC
      simp only [A, B, C, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hxAB hxC
      subst hxC
      rcases hxAB with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ <;> omega
    have hcardA : A.card = 2 * m + 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Nat.card_Ico]
      exact Nat.sub_eq_of_eq_add (by ring)
    have hcardB : B.card = 2 * m + 2 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Nat.card_Ico]
      have h1 : (m + 2) * (m + 2) - 1 = (m + 1) * (m + 1) + (2 * m + 2) :=
        Nat.sub_eq_of_eq_add (by ring)
      omega
    have hcardC : C.card = 1 := Finset.card_singleton _
    rw [hset, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB,
      hcardA, hcardB, hcardC]
    congr 1
    omega

