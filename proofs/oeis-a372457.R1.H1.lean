import OMAReductions.R_oeis_a372457_R1
import Mathlib

-- Credit: @LordMike. Shortened from the merged proof of oeis-a372457.R1.H1.
-- Source: OEIS A372457; with K the least root of k^2+k+1 mod 7^n, a prime p ≠ 7 with p^n ∣ k^2+k+1, k ≤ K
-- has p < B, p % 3 = 1, and its least root r mod p^n (listed in L) satisfies K < r, K + r + 1 < p^n.

open OMA.R_oeis_a372457_R1

lemma F {n k : ℕ} (K B : ℕ) (L : List ℕ)
    (h : 2 ≤ n ∧ 7 ^ n ∣ K ^ 2 + K + 1 ∧ K ^ 2 + K + 1 < B ^ n ∧ ∀ p < B, p.Prime ∧ p % 3 = 1 ∧ p ≠ 7 →
      ∃ r ∈ L, p ^ n ∣ r ^ 2 + r + 1 ∧ K < r ∧ K + r + 1 < p ^ n)
    (hk : IsLeast {k : ℕ | ∃ p : ℕ, p.Prime ∧ p ^ n ∣ k ^ 2 + k + 1} k) : 7 ^ n ∣ k ^ 2 + k + 1 := by
  obtain ⟨hn, h7, hB, hl⟩ := h
  have hle : k ≤ K := hk.2 ⟨7, by norm_num, h7⟩
  obtain ⟨p, hp, hd⟩ := hk.1
  by_contra hc
  have h1 := (dvd_pow_self p (by omega)).trans hd
  have h3 : p ≠ 3 := by
    rintro rfl
    exact not_nine_dvd_sq_add_add_one k ((pow_dvd_pow 3 hn).trans hd)
  have hpB : p < B := by
    by_contra hcon
    have := Nat.pow_le_pow_left (not_lt.1 hcon) n
    have := Nat.le_of_dvd (by positivity) hd
    nlinarith
  obtain ⟨r, -, hr, hKr, hs⟩ := hl p hpB ⟨hp, prime_dvd_sq_add_add_one_mod_three hp h3 h1, by rintro rfl; exact hc hd⟩
  obtain ⟨d, rfl⟩ : ∃ d, r = k + d + 1 := ⟨r - k - 1, by omega⟩
  have hm : p ^ n ∣ (d + 1) * (2 * k + d + 2) := (Nat.dvd_add_right hd).1 (by convert hr using 1; ring)
  have h3' : ¬ (p ∣ d + 1 ∧ p ∣ 2 * k + d + 2) := fun ⟨a, b⟩ =>
    h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 <|
      (Nat.dvd_add_right (dvd_pow (dvd_add a b) two_ne_zero)).1
        (by convert Nat.dvd_mul_left_of_dvd ((dvd_pow_self p (by omega)).trans hr) 4 using 1; ring))
  by_cases a : p ∣ d + 1
  · have := Nat.le_of_dvd (by omega) (hp.prime.pow_dvd_of_dvd_mul_right n (fun b => h3' ⟨a, b⟩) hm)
    omega
  · have := Nat.le_of_dvd (by omega) (hp.prime.pow_dvd_of_dvd_mul_left n a hm)
    omega

theorem OMA.solution : OMA.R_oeis_a372457_R1.H1 := fun n k h4 h10 => by
  interval_cases n
  exacts [F 1047 33 [7627, 2819, 261831] (by decide +kernel),
    F 1353 18 [150432] (by decide +kernel),
    F 34967 33 [963446, 2342958, 40373092] (by decide +kernel),
    F 82681 26 [20270682, 44702922] (by decide +kernel),
    F 2387947 40 [271264750, 3620189878, 354961099307, 300330031126] (by decide +kernel),
    F 14906455 40 [3807388854, 132248314449, 8030980436276, 24287026146320] (by decide +kernel),
    F 135967276 43 [46225386346, 1803877872224, 378185690685670, 24287026146320] (by decide +kernel)]
