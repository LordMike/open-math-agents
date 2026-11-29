import OMAReductions.R_oeis_a062518_R1
-- Credit: @LordMike

namespace R1R

/-- Search the low `f` base-`B` digits of `r` (current position `j`) for the digit `d`;
a zero digit must sit at a position at most `lim`. -/
noncomputable def hasD (B d lim : ℕ) (f : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => false)
    (fun _ ih j r => cond (Nat.beq (Nat.mod r B) d && (!Nat.beq d 0 || Nat.ble j lim)) true
      (ih (Nat.succ j) (Nat.div r B))) f

theorem hasD_spec (B d lim : ℕ) : ∀ f j r, hasD B d lim f j r = true →
    ∃ i, i < f ∧ r / B ^ i % B = d ∧ (d = 0 → j + i ≤ lim) := by
  intro f
  induction f with
  | zero => intro j r h; exact absurd h (by simp [hasD])
  | succ f ih =>
    intro j r h
    have h' : (Nat.beq (Nat.mod r B) d && (!Nat.beq d 0 || Nat.ble j lim)) = true ∨
        hasD B d lim f (Nat.succ j) (Nat.div r B) = true := by
      revert h
      show cond _ true (hasD B d lim f (Nat.succ j) (Nat.div r B)) = true → _
      cases (Nat.beq (Nat.mod r B) d && (!Nat.beq d 0 || Nat.ble j lim)) <;> simp
    rcases h' with h1 | h1
    · simp only [Bool.and_eq_true, Nat.beq_eq, Bool.or_eq_true, Bool.not_eq_true',
        Nat.ble_eq] at h1
      obtain ⟨h1, h2⟩ := h1
      refine ⟨0, by omega, by simpa using (show r % B = d from h1), fun hd => ?_⟩
      rcases h2 with h2 | h2
      · simp [hd] at h2
      · omega
    · obtain ⟨i, hi, h2, h3⟩ := ih (Nat.succ j) (Nat.div r B) h1
      refine ⟨i + 1, by omega, ?_, fun hd => by have := h3 hd; omega⟩
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact h2

/-- Check the digits `d0, d0 + 1, ..., d0 + c - 1` in the window `r`. -/
noncomputable def hasAll (B lim K r : ℕ) (c : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => true) (fun _ ih d => hasD B d lim K 0 r && ih (Nat.succ d)) c

theorem hasAll_spec (B lim K r : ℕ) : ∀ c d0, hasAll B lim K r c d0 = true →
    ∀ d, d0 ≤ d → d < d0 + c → hasD B d lim K 0 r = true := by
  intro c
  induction c with
  | zero => intro d0 _ d h1 h2; omega
  | succ c ih =>
    intro d0 h d h1 h2
    have h' : hasD B d0 lim K 0 r = true ∧ hasAll B lim K r c (Nat.succ d0) = true := by
      change (hasD B d0 lim K 0 r && hasAll B lim K r c (Nat.succ d0)) = true at h
      simpa only [Bool.and_eq_true] using h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · exact h3 ▸ h'.1
    · exact ih (Nat.succ d0) h'.2 d h3 (by omega)

theorem win (B K m i : ℕ) (hi : i < K) : m % B ^ K / B ^ i % B = m / B ^ i % B := by
  have h : B ^ K = B ^ i * B ^ (K - i) := by rw [← pow_add]; congr 1; omega
  rw [h, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact dvd_pow_self B (by omega)

theorem mem_of_hasD (B d lim K m : ℕ) (hB : 2 ≤ B) (hlim : ∀ i, i ≤ lim → B ^ i ≤ m)
    (h : hasD B d lim K 0 (m % B ^ K) = true) : d ∈ Nat.digits B m := by
  obtain ⟨i, hi, h1, h2⟩ := hasD_spec B d lim K 0 _ h
  rw [win B K m i hi] at h1
  have hle : B ^ i ≤ m := by
    by_cases hd : d = 0
    · exact hlim i (by have := h2 hd; omega)
    · by_contra hc
      have : m / B ^ i = 0 := Nat.div_eq_of_lt (by omega)
      rw [this] at h1
      exact hd (by simpa using h1.symm)
  have hlen : i < (Nat.digits B m).length := (Nat.lt_digits_length_iff (by omega) m).2 hle
  have hget := Nat.getD_digits m i hB
  rw [h1, List.getD_eq_getElem _ _ hlen] at hget
  rw [← hget]
  exact List.getElem_mem hlen

/-- Walk `k, k + 1, ..., k + n - 1` with `r = b ^ k mod M`, checking `c` digits from `d0` at each
`k`, a zero digit at a position at most `c1 * k / c2`. -/
noncomputable def run (b B c d0 c1 c2 K M : ℕ) (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => true)
    (fun _ ih k r => hasAll B (Nat.div (Nat.mul c1 k) c2) K r c d0 &&
      ih (Nat.succ k) (Nat.mod (Nat.mul b r) M)) n

theorem run_spec (b B c d0 c1 c2 K M : ℕ) (hM : M = B ^ K) : ∀ n k,
    run b B c d0 c1 c2 K M n k (b ^ k % M) = true →
    ∀ t, t < n → hasAll B (c1 * (k + t) / c2) K (b ^ (k + t) % B ^ K) c d0 = true := by
  intro n
  induction n with
  | zero => intro k _ t ht; omega
  | succ n ih =>
    intro k h t ht
    have h' : hasAll B (Nat.div (Nat.mul c1 k) c2) K (b ^ k % M) c d0 = true ∧
        run b B c d0 c1 c2 K M n (Nat.succ k) (Nat.mod (Nat.mul b (b ^ k % M)) M) = true := by
      change (hasAll B (Nat.div (Nat.mul c1 k) c2) K (b ^ k % M) c d0 &&
        run b B c d0 c1 c2 K M n (Nat.succ k) (Nat.mod (Nat.mul b (b ^ k % M)) M)) = true at h
      simpa only [Bool.and_eq_true] using h
    rcases t with _ | t
    · rw [Nat.add_zero, ← hM]
      exact h'.1
    · have h2 : Nat.mod (Nat.mul b (b ^ k % M)) M = b ^ (Nat.succ k) % M := by
        show b * (b ^ k % M) % M = b ^ (k + 1) % M
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ, mul_comm]
      rw [h2] at h'
      have := ih (Nat.succ k) h'.2 t (by omega)
      rwa [show Nat.succ k + t = k + (t + 1) by omega] at this

/-- The digit facts for every exponent in `[k, k + n)` from one kernel run. -/
theorem digits_of_run (b B c d0 c1 c2 K n k : ℕ) (hB : 2 ≤ B)
    (hlim : ∀ e i, i ≤ c1 * e / c2 → B ^ i ≤ b ^ e)
    (h : run b B c d0 c1 c2 K (B ^ K) n k (b ^ k % B ^ K) = true) :
    ∀ e, k ≤ e → e < k + n → ∀ d, d0 ≤ d → d < d0 + c → d ∈ Nat.digits B (b ^ e) := by
  intro e he1 he2 d hd1 hd2
  have h1 := run_spec b B c d0 c1 c2 K (B ^ K) rfl n k h (e - k) (by omega)
  rw [show k + (e - k) = e by omega] at h1
  exact mem_of_hasD B d _ K _ hB (hlim e) (hasAll_spec B _ K _ c d0 h1 d hd1 hd2)

end R1R

namespace R1R

/-- One pass over the low `f` base-`B` digits of `r` (current position `j`), recording the digits
seen in the bit mask `s` (a zero only at a position at most `lim`); true once all ten are seen. -/
noncomputable def scan (B lim : ℕ) (f : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ s => Nat.beq s 1023)
    (fun _ ih j r s => cond (Nat.beq s 1023) true
      (ih (Nat.succ j) (Nat.div r B)
        (cond (!Nat.beq (Nat.mod r B) 0 || Nat.ble j lim) (Nat.lor s (Nat.pow 2 (Nat.mod r B))) s))) f

theorem full_bit (d : ℕ) (hd : d < 10) : Nat.testBit 1023 d = true := by
  interval_cases d <;> decide

theorem scan_spec (B lim : ℕ) : ∀ f j r s, scan B lim f j r s = true → ∀ d, d < 10 →
    Nat.testBit s d = true ∨ ∃ i, i < f ∧ r / B ^ i % B = d ∧ (d = 0 → j + i ≤ lim) := by
  intro f
  induction f with
  | zero =>
    intro j r s h d hd
    left
    have hs : s = 1023 := by simpa using (show Nat.beq s 1023 = true from h)
    subst hs; exact full_bit d hd
  | succ f ih =>
    intro j r s h d hd
    by_cases hs : s = 1023
    · left; subst hs; exact full_bit d hd
    · have hb : Nat.beq s 1023 = false := by
        cases hc : Nat.beq s 1023
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hc) hs
      have h' : scan B lim f (Nat.succ j) (Nat.div r B)
          (cond (!Nat.beq (Nat.mod r B) 0 || Nat.ble j lim)
            (Nat.lor s (Nat.pow 2 (Nat.mod r B))) s) = true := by
        have h0 := h
        change cond (Nat.beq s 1023) true _ = true at h0
        rw [hb] at h0
        exact h0
      rcases ih _ _ _ h' d hd with h2 | ⟨i, hi, h3, h4⟩
      · cases hc : (!Nat.beq (Nat.mod r B) 0 || Nat.ble j lim)
        · rw [hc] at h2; left; exact h2
        · rw [hc] at h2
          have h5 : Nat.testBit (s ||| 2 ^ (r % B)) d = true := h2
          rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at h5
          rcases h5 with h5 | h5
          · left; exact h5
          · right
            have h6 : r % B = d := by simpa using h5
            refine ⟨0, by omega, by simpa using h6, fun hd0 => ?_⟩
            simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq] at hc
            rcases hc with hc | hc
            · have : Nat.beq (Nat.mod r B) 0 = true := by
                rw [Nat.beq_eq]; exact (show r % B = 0 by omega)
              rw [this] at hc; exact absurd hc (by decide)
            · omega
      · right
        refine ⟨i + 1, by omega, ?_, fun hd0 => by have := h4 hd0; omega⟩
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        exact h3

theorem mem_of_scan (B lim K m : ℕ) (hB : 2 ≤ B) (hlim : ∀ i, i ≤ lim → B ^ i ≤ m)
    (h : scan B lim K 0 (m % B ^ K) 0 = true) (d : ℕ) (hd : d < 10) : d ∈ Nat.digits B m := by
  rcases scan_spec B lim K 0 _ 0 h d hd with h1 | ⟨i, hi, h1, h2⟩
  · simp at h1
  rw [win B K m i hi] at h1
  have hle : B ^ i ≤ m := by
    by_cases hd : d = 0
    · exact hlim i (by have := h2 hd; omega)
    · by_contra hc
      have : m / B ^ i = 0 := Nat.div_eq_of_lt (by omega)
      rw [this] at h1
      exact hd (by simpa using h1.symm)
  have hlen : i < (Nat.digits B m).length := (Nat.lt_digits_length_iff (by omega) m).2 hle
  have hget := Nat.getD_digits m i hB
  rw [h1, List.getD_eq_getElem _ _ hlen] at hget
  rw [← hget]
  exact List.getElem_mem hlen

/-- Walk `k, ..., k + n - 1` with `r = b ^ k mod M`, scanning for all ten digits at each `k`. -/
noncomputable def runA (b B c1 c2 K M : ℕ) (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => true)
    (fun _ ih k r => scan B (Nat.div (Nat.mul c1 k) c2) K 0 r 0 &&
      ih (Nat.succ k) (Nat.mod (Nat.mul b r) M)) n

theorem runA_spec (b B c1 c2 K M : ℕ) (hM : M = B ^ K) : ∀ n k,
    runA b B c1 c2 K M n k (b ^ k % M) = true →
    ∀ t, t < n → scan B (c1 * (k + t) / c2) K 0 (b ^ (k + t) % B ^ K) 0 = true := by
  intro n
  induction n with
  | zero => intro k _ t ht; omega
  | succ n ih =>
    intro k h t ht
    have h' : scan B (Nat.div (Nat.mul c1 k) c2) K 0 (b ^ k % M) 0 = true ∧
        runA b B c1 c2 K M n (Nat.succ k) (Nat.mod (Nat.mul b (b ^ k % M)) M) = true := by
      change (scan B (Nat.div (Nat.mul c1 k) c2) K 0 (b ^ k % M) 0 &&
        runA b B c1 c2 K M n (Nat.succ k) (Nat.mod (Nat.mul b (b ^ k % M)) M)) = true at h
      simpa only [Bool.and_eq_true] using h
    rcases t with _ | t
    · rw [Nat.add_zero, ← hM]
      exact h'.1
    · have h2 : Nat.mod (Nat.mul b (b ^ k % M)) M = b ^ (Nat.succ k) % M := by
        show b * (b ^ k % M) % M = b ^ (k + 1) % M
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ, mul_comm]
      rw [h2] at h'
      have := ih (Nat.succ k) h'.2 t (by omega)
      rwa [show Nat.succ k + t = k + (t + 1) by omega] at this

theorem all_digits_of_runA (b B c1 c2 K n k : ℕ) (hB : 2 ≤ B)
    (hlim : ∀ e i, i ≤ c1 * e / c2 → B ^ i ≤ b ^ e)
    (h : runA b B c1 c2 K (B ^ K) n k (b ^ k % B ^ K) = true) :
    ∀ e, k ≤ e → e < k + n → ∀ d, d < 10 → d ∈ Nat.digits B (b ^ e) := by
  intro e he1 he2 d hd
  have h1 := runA_spec b B c1 c2 K (B ^ K) rfl n k h (e - k) (by omega)
  rw [show k + (e - k) = e by omega] at h1
  exact mem_of_scan B _ K _ hB (hlim e) h1 d hd

end R1R

/-- Structural decimal digit list with fuel `f`. -/
noncomputable def R1N.digF : ℕ → ℕ → List ℕ :=
  Nat.rec (fun _ => []) (fun _ ih r => if r = 0 then [] else r % 10 :: ih (r / 10))

theorem R1N.digF_eq : ∀ f r : ℕ, r < 10 ^ f → R1N.digF f r = Nat.digits 10 r := by
  intro f
  induction f with
  | zero => intro r h; simp at h; subst h; rfl
  | succ f ih =>
    intro r h
    by_cases hr : r = 0
    · subst hr; rfl
    · show (if r = 0 then [] else r % 10 :: R1N.digF f (r / 10)) = _
      rw [if_neg hr, ih (r / 10) (by rw [pow_succ] at h; omega),
        Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hr)]

theorem R1N.fin_iff (m : ℕ) : (Nat.digits 10 m).toFinset = Finset.range 10 ↔
    ∀ d < 10, d ∈ Nat.digits 10 m := by
  constructor
  · intro h d hd
    rw [← List.mem_toFinset, h]
    exact Finset.mem_range.2 hd
  · intro h
    ext d
    simp only [List.mem_toFinset, Finset.mem_range]
    exact ⟨fun hd => Nat.digits_lt_base (by norm_num) hd, h d⟩

theorem R1N.hlimG (b c1 c2 : ℕ) (hb : 1 ≤ b) (h : 10 ^ c1 ≤ b ^ c2) (hc1 : 0 < c1) (hc2 : 0 < c2) :
    ∀ e i, i ≤ c1 * e / c2 → 10 ^ i ≤ b ^ e := by
  intro e i hi
  have h1 : c2 * i ≤ c1 * e := by
    have := (Nat.le_div_iff_mul_le hc2).1 hi
    rw [Nat.mul_comm]
    exact this
  have h2 : (10 ^ i) ^ c1 ≤ (b ^ e) ^ c1 := calc
    (10 ^ i) ^ c1 = (10 ^ c1) ^ i := by rw [← pow_mul, mul_comm, pow_mul]
    _ ≤ (b ^ c2) ^ i := Nat.pow_le_pow_left h i
    _ = b ^ (c2 * i) := by rw [← pow_mul]
    _ ≤ b ^ (c1 * e) := Nat.pow_le_pow_right hb h1
    _ = (b ^ e) ^ c1 := by rw [← pow_mul, mul_comm]
  exact (Nat.pow_le_pow_iff_left (by omega)).1 h2

theorem R1N.mem_pow10 : ∀ k m d : ℕ, 0 < m → d ∈ Nat.digits 10 m → d ∈ Nat.digits 10 (10 ^ k * m) := by
  intro k
  induction k with
  | zero => intro m d _ h; simpa using h
  | succ k ih =>
    intro m d hm h
    have hpos : 0 < 10 ^ k * m := by positivity
    rw [pow_succ, mul_comm (10 ^ k) 10, mul_assoc, Nat.digits_def' (by norm_num) (by omega),
      Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by norm_num : 0 < 10)]
    exact List.mem_cons_of_mem _ (ih m d hm h)

/-- Zero-digit position factors: `10 ^ c ≤ n ^ 20` with `c` the entry at `n`. -/
def R1N.c1tab : List ℕ := [0, 0, 6, 9, 12, 13, 15, 16, 18, 19, 0, 20, 21, 22, 22, 23, 24, 24, 25, 25, 0, 26, 26, 27, 27, 27, 28, 28, 28, 29, 0, 29, 30, 30, 30, 30, 31, 31, 31, 31, 0, 32, 32, 32, 32, 33, 33, 33, 33, 33, 0, 34, 34, 34, 34, 34, 34, 35, 35, 35, 0, 35, 35, 35, 36, 36, 36, 36, 36, 36]

/-- All kernel checks, one per listed pair. -/
theorem allchk : ∀ q ∈ OMA.S_oeis_a062518.data,
    q.1 ^ q.2 < 10 ^ 250 ∧ ¬ (∀ d : ℕ, d < 10 → d ∈ R1N.digF 250 (q.1 ^ q.2)) ∧ q.2 < 1000 ∧
    (q.1 % 10 = 0 → (q.1 / 10, q.2) ∈ OMA.S_oeis_a062518.data ∧ (q.1 / 10) % 10 ≠ 0 ∧ 0 < q.1 / 10) ∧
    (q.1 % 10 ≠ 0 → 1 ≤ q.1 ∧ 0 < R1N.c1tab.getD q.1 0 ∧ 10 ^ R1N.c1tab.getD q.1 0 ≤ q.1 ^ 20 ∧
      R1R.runA q.1 10 (R1N.c1tab.getD q.1 0) 20 200 (10 ^ 200) (1000 - q.2) (q.2 + 1)
        (q.1 ^ (q.2 + 1) % 10 ^ 200) = true) := by
  decide +kernel

theorem pos_case : ∀ q ∈ OMA.S_oeis_a062518.data, q.1 % 10 ≠ 0 → ∀ e : ℕ, q.2 < e → e ≤ 1000 →
    ∀ d : ℕ, d < 10 → d ∈ Nat.digits 10 (q.1 ^ e) := by
  intro q hq h10 e he1 he2 d hd
  obtain ⟨_, _, hlt2, _, hn⟩ := allchk q hq
  obtain ⟨hb, hc, hpow, hrun⟩ := hn h10
  exact R1R.all_digits_of_runA q.1 10 _ 20 200 (1000 - q.2) (q.2 + 1) (by norm_num)
    (R1N.hlimG q.1 _ 20 hb hpow hc (by norm_num)) hrun e (by omega) (by omega) d hd

theorem OMA.solution : OMA.R_oeis_a062518_R1.H1 := by
  unfold OMA.R_oeis_a062518_R1.H1
  intro q hq
  obtain ⟨hlt, hneg, _, hm, _⟩ := allchk q hq
  refine ⟨?_, ?_⟩
  · unfold OMA.S_oeis_a062518.Pandigital
    rw [R1N.fin_iff, ← R1N.digF_eq 250 _ hlt]
    exact hneg
  · intro e he1 he2
    unfold OMA.S_oeis_a062518.Pandigital
    rw [R1N.fin_iff]
    intro d hd
    by_cases h10 : q.1 % 10 = 0
    · obtain ⟨hmem, hc10, hcpos⟩ := hm h10
      have h := pos_case _ hmem hc10 e he1 he2 d hd
      have hq1 : q.1 = 10 * (q.1 / 10) := by omega
      rw [hq1, mul_pow]
      exact R1N.mem_pow10 e _ d (pow_pos hcpos e) h
    · exact pos_case q hq h10 e he1 he2 d hd
