import OMAStatements.S_mo_243820
import Mathlib
-- Credit: @LordMike

open MeasureTheory Set Filter Topology Real

namespace M243

/-! ## Definitions -/

/-- `p n s = (-1)^n L_n(2s)`. -/
noncomputable def p (n : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-1) ^ (n - k) * 2 ^ k * s ^ k / (k.factorial : ℝ)

/-- probabilists' Hermite polynomials. -/
noncomputable def He : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, v => v
  | k + 2, v => v * He (k + 1) v - ((k : ℝ) + 1) * He k v

noncomputable def a (k : ℕ) (v : ℝ) : ℝ := He k v ^ 2 / (k.factorial : ℝ)

noncomputable def γ (j : ℕ) : ℝ := ((2 * j).choose j : ℝ) / 4 ^ j

noncomputable def U (m : ℕ) (v : ℝ) : ℝ := ∑ j ∈ Finset.range (m / 2 + 1), γ j * a (m - 2 * j) v

/-- `R n = U n + U (n-1)` (with `U (-1) = 0`). -/
noncomputable def R : ℕ → ℝ → ℝ
  | 0, v => U 0 v
  | n + 1, v => U (n + 1) v + U n v

noncomputable def K (ε b : ℝ) : ℝ := (arctan ((1 + b) / ε) + arctan ((1 - b) / ε)) / 2

noncomputable def F (n : ℕ) (x t : ℝ) : ℝ :=
  Real.sin t / (t * Real.sqrt (1 + t ^ 2 * x ^ 2)) *
    Real.cos ((1 + 2 * (n : ℝ)) * Real.arctan (x * t))

/-! ## Positivity part -/

lemma He_succ2 (k : ℕ) (v : ℝ) : He (k + 2) v = v * He (k + 1) v - ((k : ℝ) + 1) * He k v := rfl

lemma He_succ2' (k : ℕ) (v : ℝ) :
    He (k + 1 + 1) v = v * He (k + 1) v - ((k : ℝ) + 1) * He k v := rfl

lemma He_deriv_pair (k : ℕ) :
    (∀ v, HasDerivAt (He (k + 1)) (((k : ℝ) + 1) * He k v) v) ∧
    (∀ v, HasDerivAt (He (k + 2)) (((k : ℝ) + 2) * He (k + 1) v) v) := by
  induction k with
  | zero =>
    have h1 : ∀ v, HasDerivAt (He 1) ((((0 : ℕ) : ℝ) + 1) * He 0 v) v := by
      intro v
      have e : He 1 = fun w => w := funext fun w => rfl
      rw [e]
      simpa [He] using hasDerivAt_id' v
    refine ⟨h1, fun v => ?_⟩
    have e : He (0 + 2) = fun w => w * He 1 w - (((0 : ℕ) : ℝ) + 1) * He 0 w :=
      funext fun w => rfl
    rw [e]
    have h0 : HasDerivAt (He 0) 0 v := by
      have e0 : He 0 = fun _ => 1 := funext fun _ => rfl
      rw [e0]; exact hasDerivAt_const v 1
    refine (((hasDerivAt_id' v).mul (h1 v)).sub (h0.const_mul _)).congr_deriv ?_
    simp [He]; ring
  | succ k ih =>
    refine ⟨fun v => (ih.2 v).congr_deriv (by push_cast; ring), fun v => ?_⟩
    have e : He (k + 1 + 2) =
        fun w => w * He (k + 2) w - (((k + 1 : ℕ) : ℝ) + 1) * He (k + 1) w :=
      funext fun w => rfl
    rw [e]
    refine (((hasDerivAt_id' v).mul (ih.2 v)).sub ((ih.1 v).const_mul _)).congr_deriv ?_
    rw [show k + 1 + 1 = k + 2 from rfl, He_succ2]; push_cast; ring

lemma He_deriv (k : ℕ) (v : ℝ) : HasDerivAt (He (k + 1)) (((k : ℝ) + 1) * He k v) v :=
  (He_deriv_pair k).1 v

lemma a_deriv1 (k : ℕ) (v : ℝ) :
    HasDerivAt (a (k + 1)) (2 * He (k + 1) v * He k v / (k.factorial : ℝ)) v := by
  have e : a (k + 1) = fun w => He (k + 1) w ^ 2 / ((k + 1).factorial : ℝ) := funext fun w => rfl
  rw [e]
  refine (((He_deriv k v).pow 2).div_const ((k + 1).factorial : ℝ)).congr_deriv ?_
  rw [Nat.factorial_succ]; push_cast; field_simp

lemma a_deriv (k : ℕ) (v : ℝ) :
    HasDerivAt (fun w => a (k + 1) w + a k w) (2 * v * a k v) v := by
  cases k with
  | zero =>
    have e : (fun w => a (0 + 1) w + a 0 w) = fun w => a 1 w + 1 :=
      funext fun w => by simp [a, He]
    rw [e]
    refine ((a_deriv1 0 v).add_const 1).congr_deriv ?_
    simp [a, He]
  | succ j =>
    refine ((a_deriv1 (j + 1) v).add (a_deriv1 j v)).congr_deriv ?_
    simp only [a]
    rw [He_succ2', Nat.factorial_succ]; push_cast; field_simp; ring

lemma U_deriv (m : ℕ) (v : ℝ) :
    HasDerivAt (fun w => U (m + 1) w + U m w) (2 * v * U m v) v := by
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' m
  · have e : (fun w => U (2 * i + 1) w + U (2 * i) w) = fun w =>
        ∑ j ∈ Finset.range (i + 1), γ j * (a (2 * i - 2 * j + 1) w + a (2 * i - 2 * j) w) := by
      funext w
      simp only [U]
      rw [show (2 * i + 1) / 2 = i by omega, show 2 * i / 2 = i by omega,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [show 2 * i + 1 - 2 * j = 2 * i - 2 * j + 1 by omega]; ring
    rw [e]
    refine (HasDerivAt.fun_sum (u := Finset.range (i + 1))
      (fun j _ => (a_deriv (2 * i - 2 * j) v).const_mul (γ j))).congr_deriv ?_
    simp only [U]
    rw [show 2 * i / 2 = i by omega, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · have e : (fun w => U (2 * i + 1 + 1) w + U (2 * i + 1) w) = fun w =>
        ∑ j ∈ Finset.range (i + 1),
          γ j * (a (2 * i + 1 - 2 * j + 1) w + a (2 * i + 1 - 2 * j) w) + γ (i + 1) := by
      funext w
      simp only [U]
      rw [show (2 * i + 1 + 1) / 2 = i + 1 by omega, show (2 * i + 1) / 2 = i by omega,
        Finset.sum_range_succ _ (i + 1), show 2 * i + 1 + 1 - 2 * (i + 1) = 0 by omega,
        add_right_comm, ← Finset.sum_add_distrib]
      have ha : a 0 w = 1 := by simp [a, He]
      rw [ha, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [show 2 * i + 1 + 1 - 2 * j = 2 * i + 1 - 2 * j + 1 by omega]; ring
    rw [e]
    refine ((HasDerivAt.fun_sum (u := Finset.range (i + 1))
      (fun j _ => (a_deriv (2 * i + 1 - 2 * j) v).const_mul (γ j))).add_const
        (γ (i + 1))).congr_deriv ?_
    simp only [U]
    rw [show (2 * i + 1) / 2 = i by omega, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

lemma γ_succ (j : ℕ) : 2 * ((j : ℝ) + 1) * γ (j + 1) = (2 * j + 1) * γ j := by
  have h := Nat.succ_mul_centralBinom_succ j
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  have h' : ((j : ℝ) + 1) * ((2 * (j + 1)).choose (j + 1) : ℝ) =
      2 * (2 * j + 1) * ((2 * j).choose j : ℝ) := by exact_mod_cast h
  unfold γ
  rw [pow_succ]
  field_simp
  linear_combination 2 * h'

lemma γ_pos (j : ℕ) : 0 < γ j :=
  div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity)

lemma γ_B (i : ℕ) :
    2 * ∑ k ∈ Finset.range (i + 1), (k : ℝ) * (γ k * γ (i - k)) =
      i * ∑ k ∈ Finset.range (i + 1), γ k * γ (i - k) := by
  have hr : ∑ k ∈ Finset.range (i + 1), (k : ℝ) * (γ k * γ (i - k)) =
      ∑ k ∈ Finset.range (i + 1), ((i - k : ℕ) : ℝ) * (γ k * γ (i - k)) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [show i + 1 - 1 - k = i - k by omega, show i - (i - k) = k by omega]; ring
  rw [two_mul]
  nth_rewrite 2 [hr]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [Nat.cast_sub (by omega)]; ring

lemma γ_conv (i : ℕ) : ∑ j ∈ Finset.range (i + 1), γ j * γ (i - j) = 1 := by
  induction i with
  | zero => simp [γ]
  | succ i ih =>
    have hB := γ_B (i + 1)
    have hB' := γ_B i
    have hs : ∑ k ∈ Finset.range (i + 1 + 1), (k : ℝ) * (γ k * γ (i + 1 - k)) =
        ∑ k ∈ Finset.range (i + 1), ((2 * (k : ℝ) + 1) / 2) * (γ k * γ (i - k)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show i + 1 - (k + 1) = i - k by omega]
      have := γ_succ k
      push_cast
      linear_combination (γ (i - k) / 2) * this
    have hsplit : ∑ k ∈ Finset.range (i + 1), ((2 * (k : ℝ) + 1) / 2) * (γ k * γ (i - k)) =
        ∑ k ∈ Finset.range (i + 1), (k : ℝ) * (γ k * γ (i - k)) +
          (1 / 2) * ∑ k ∈ Finset.range (i + 1), γ k * γ (i - k) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [ih] at hB' hsplit
    rw [hs, hsplit] at hB
    have hpos : ((i : ℝ) + 1) ≠ 0 := by positivity
    push_cast at hB
    apply mul_left_cancel₀ hpos
    linarith

lemma He_zero_odd (j : ℕ) : He (2 * j + 1) 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring, He_succ2, ih]; ring

lemma a_zero_even (j : ℕ) : a (2 * j) 0 = γ j := by
  induction j with
  | zero => simp [a, He, γ]
  | succ j ih =>
    have hH : He (2 * (j + 1)) 0 = -((2 * (j : ℝ)) + 1) * He (2 * j) 0 := by
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, He_succ2]; push_cast; ring
    have hg := γ_succ j
    unfold a at ih ⊢
    rw [← ih] at hg
    have hF : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
    have hj : (2 * ((j : ℝ) + 1)) ≠ 0 := by positivity
    have hγ : γ (j + 1) = (2 * j + 1) * (He (2 * j) 0 ^ 2 / ((2 * j).factorial : ℝ)) /
        (2 * ((j : ℝ) + 1)) := by
      rw [eq_div_iff hj]; linarith
    rw [hγ, hH, show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring

lemma a_zero_odd (j : ℕ) : a (2 * j + 1) 0 = 0 := by simp [a, He_zero_odd]

lemma U_zero (m : ℕ) : U m 0 = if Even m then 1 else 0 := by
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [if_pos (even_two_mul i), U, show 2 * i / 2 = i by omega, ← γ_conv i]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [show 2 * i - 2 * j = 2 * (i - j) by omega, a_zero_even]
  · rw [if_neg (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one i)), U]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range, show (2 * i + 1) / 2 = i by omega] at hj
    rw [show 2 * i + 1 - 2 * j = 2 * (i - j) + 1 by omega, a_zero_odd, mul_zero]

lemma U_nonneg (m : ℕ) (v : ℝ) : 0 ≤ U m v :=
  Finset.sum_nonneg fun j _ => mul_nonneg (γ_pos j).le (by unfold a; positivity)

lemma U_pos_even (i : ℕ) (v : ℝ) : 0 < U (2 * i) v := by
  rw [U, show 2 * i / 2 = i by omega, Finset.sum_range_succ, Nat.sub_self]
  have ha : a 0 v = 1 := by simp [a, He]
  rw [ha, mul_one]
  exact add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun j _ => mul_nonneg (γ_pos j).le (by unfold a; positivity)) (γ_pos i)

lemma R_pos (n : ℕ) (v : ℝ) : 0 < R n v := by
  cases n with
  | zero => show 0 < U 0 v; simpa using U_pos_even 0 v
  | succ n =>
    show 0 < U (n + 1) v + U n v
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' n
    · linarith [U_nonneg (2 * i + 1) v, U_pos_even i v]
    · have := U_pos_even (i + 1) v
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring] at this
      linarith [U_nonneg (2 * i + 1) v]

lemma p_succ_add (m : ℕ) (r : ℝ) :
    p (m + 1) r + p m r = ∑ k ∈ Finset.range (m + 1),
      (m.choose k : ℝ) * (-1) ^ (m - k) * 2 ^ (k + 1) * r ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have h1 : p (m + 1) r = ∑ k ∈ Finset.range (m + 1), (((m + 1).choose (k + 1) : ℝ) *
      (-1) ^ (m + 1 - (k + 1)) * 2 ^ (k + 1) * r ^ (k + 1) / ((k + 1).factorial : ℝ)) +
      (-1) ^ (m + 1) := by
    rw [p, Finset.sum_range_succ']; congr 1; simp
  have h2 : p m r = ∑ k ∈ Finset.range m, ((m.choose (k + 1) : ℝ) * (-1) ^ (m - (k + 1)) *
      2 ^ (k + 1) * r ^ (k + 1) / ((k + 1).factorial : ℝ)) + (-1) ^ m := by
    rw [p, Finset.sum_range_succ']; congr 1; simp
  have h3 : ∀ k ∈ Finset.range (m + 1), (((m + 1).choose (k + 1) : ℝ) *
      (-1) ^ (m + 1 - (k + 1)) * 2 ^ (k + 1) * r ^ (k + 1) / ((k + 1).factorial : ℝ)) =
      (m.choose k : ℝ) * (-1) ^ (m - k) * 2 ^ (k + 1) * r ^ (k + 1) / ((k + 1).factorial : ℝ) -
      (m.choose (k + 1) : ℝ) * (-1) ^ (m - (k + 1)) * 2 ^ (k + 1) * r ^ (k + 1) /
        ((k + 1).factorial : ℝ) := by
    intro k _
    rw [Nat.choose_succ_succ', Nat.add_sub_add_right]
    push_cast
    rcases lt_or_ge k m with hk | hk
    · rw [show m - k = m - (k + 1) + 1 by omega, pow_succ]; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : m < k + 1)]; simp
  have h4 : ∑ k ∈ Finset.range (m + 1), ((m.choose (k + 1) : ℝ) * (-1) ^ (m - (k + 1)) *
      2 ^ (k + 1) * r ^ (k + 1) / ((k + 1).factorial : ℝ)) =
      ∑ k ∈ Finset.range m, ((m.choose (k + 1) : ℝ) * (-1) ^ (m - (k + 1)) *
      2 ^ (k + 1) * r ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : m < m + 1)]; simp
  rw [h1, h2, Finset.sum_congr rfl h3, Finset.sum_sub_distrib, h4]
  ring

lemma p_deriv (m : ℕ) (s : ℝ) :
    HasDerivAt (fun r => p (m + 1) r + p m r) (2 * p m s) s := by
  have e : (fun r => p (m + 1) r + p m r) = fun r => ∑ k ∈ Finset.range (m + 1),
      (m.choose k : ℝ) * (-1) ^ (m - k) * 2 ^ (k + 1) * r ^ (k + 1) / ((k + 1).factorial : ℝ) :=
    funext (p_succ_add m)
  rw [e]
  have hs : ∀ k ∈ Finset.range (m + 1), HasDerivAt (fun r => (m.choose k : ℝ) * (-1) ^ (m - k) *
      2 ^ (k + 1) * r ^ (k + 1) / ((k + 1).factorial : ℝ))
      ((m.choose k : ℝ) * (-1) ^ (m - k) * 2 ^ (k + 1) * (((k + 1 : ℕ) : ℝ) * s ^ k) /
        ((k + 1).factorial : ℝ)) s := fun k _ => by
    simpa using ((hasDerivAt_pow (k + 1) s).const_mul
      ((m.choose k : ℝ) * (-1) ^ (m - k) * 2 ^ (k + 1))).div_const ((k + 1).factorial : ℝ)
  refine (HasDerivAt.fun_sum hs).congr_deriv ?_
  rw [p, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.factorial_succ]; push_cast; field_simp; ring

lemma p_zero (m : ℕ) : p m 0 = (-1) ^ m := by
  simp [p, Finset.sum_range_succ']

lemma p0 (s : ℝ) : p 0 s = 1 := by simp [p]

lemma U0 (v : ℝ) : U 0 v = 1 := by simp [U, γ, a, He]

lemma sq_deriv (v : ℝ) : HasDerivAt (fun w : ℝ => w ^ 2 / 2) v v := by
  exact ((hasDerivAt_pow 2 v).div_const 2).congr_deriv (by norm_num)

lemma p_eq_U' (m : ℕ) : ∀ v, p (m + 1) (v ^ 2 / 2) = U (m + 1) v - U m v := by
  induction m with
  | zero =>
    intro v
    simp [p, U, γ, a, He, Finset.sum_range_succ]
    ring
  | succ m ih =>
    intro v
    have hd : ∀ x, HasDerivAt (fun w => (p (m + 1 + 1) (w ^ 2 / 2) + p (m + 1) (w ^ 2 / 2)) -
        (U (m + 1 + 1) w - U m w)) 0 x := by
      intro x
      have h1 := (p_deriv (m + 1) (x ^ 2 / 2)).comp x (sq_deriv x)
      have h2 := (U_deriv (m + 1) x).sub (U_deriv m x)
      have e : (fun w => (p (m + 1 + 1) (w ^ 2 / 2) + p (m + 1) (w ^ 2 / 2)) -
          (U (m + 1 + 1) w - U m w)) = fun w => (p (m + 1 + 1) (w ^ 2 / 2) +
          p (m + 1) (w ^ 2 / 2)) - ((U (m + 1 + 1) w + U (m + 1) w) - (U (m + 1) w + U m w)) :=
        funext fun w => by ring
      rw [e]
      exact (h1.sub h2).congr_deriv (by rw [ih x]; ring)
    have hc := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
      (fun x => (hd x).deriv) v 0
    have hz : (0 : ℝ) ^ 2 / 2 = 0 := by norm_num
    rw [hz, p_zero, p_zero, U_zero, U_zero] at hc
    have hpar : Even (m + 1 + 1) ↔ Even m := by
      rw [add_assoc, Nat.even_add]; simp
    rw [if_congr hpar rfl rfl, sub_self, sub_zero] at hc
    have hih := ih v
    have h0 : ((-1 : ℝ) ^ (m + 1 + 1) + (-1) ^ (m + 1)) = 0 := by ring
    linarith

lemma p_eq_U (m : ℕ) (v : ℝ) :
    p (m + 1) (v ^ 2 / 2) = U (m + 1) v - U m v ∧ p 0 (v ^ 2 / 2) = U 0 v :=
  ⟨p_eq_U' m v, by rw [p0, U0]⟩

lemma R_ftc (n : ℕ) (v : ℝ) :
    HasDerivAt (fun w => -(Real.exp (-(w ^ 2 / 2)) * R n w))
      (Real.exp (-(v ^ 2 / 2)) * p n (v ^ 2 / 2) * v) v := by
  have he : HasDerivAt (fun w => Real.exp (-(w ^ 2 / 2))) (Real.exp (-(v ^ 2 / 2)) * (-v)) v :=
    (sq_deriv v).neg.exp
  cases n with
  | zero =>
    have e : R 0 = fun _ => 1 := funext fun w => U0 w
    rw [e]
    exact (he.mul_const 1).neg.congr_deriv (by rw [p0]; ring)
  | succ n =>
    have hR : HasDerivAt (R (n + 1)) (2 * v * U n v) v := by
      have e : R (n + 1) = fun w => U (n + 1) w + U n w := funext fun w => rfl
      rw [e]; exact U_deriv n v
    exact (he.mul hR).neg.congr_deriv (by rw [(p_eq_U n v).1]; simp only [R]; ring)

lemma R_zero (n : ℕ) : R n 0 = 1 := by
  cases n with
  | zero => exact U0 0
  | succ n =>
    show U (n + 1) 0 + U n 0 = 1
    rw [U_zero, U_zero]
    rcases Nat.even_or_odd n with h | h
    · simp [h, Nat.even_add_one]
    · have h' : ¬Even n := Nat.not_even_iff_odd.mpr h
      simp [h', Nat.even_add_one]

lemma p_cont (n : ℕ) : Continuous (p n) := by
  unfold p; fun_prop

lemma tail_lt (n : ℕ) {Y : ℝ} (hY : 0 < Y) :
    ∫ s in (0 : ℝ)..Y, Real.exp (-s) * p n s < 1 := by
  have hY2 : (0 : ℝ) ≤ 2 * Y := by linarith
  have hb : Real.sqrt (2 * Y) ^ 2 / 2 = Y := by rw [Real.sq_sqrt hY2]; ring
  have h0 : (0 : ℝ) ^ 2 / 2 = 0 := by norm_num
  have hpc := p_cont n
  have hcont : Continuous (fun s => Real.exp (-s) * p n s) := by fun_prop
  have h1 := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := Real.sqrt (2 * Y))
    (f := fun w => w ^ 2 / 2) (f' := fun w => w) (g := fun s => Real.exp (-s) * p n s)
    (fun x _ => sq_deriv x) continuousOn_id hcont
  simp only [Function.comp_apply, hb, h0] at h1
  rw [← h1]
  have hint : IntervalIntegrable (fun x => Real.exp (-(x ^ 2 / 2)) * p n (x ^ 2 / 2) * x)
      volume 0 (Real.sqrt (2 * Y)) := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => R_ftc n x) hint]
  simp only [hb, h0]
  rw [R_zero, neg_zero, Real.exp_zero]
  have := mul_pos (Real.exp_pos (-Y)) (R_pos n (Real.sqrt (2 * Y)))
  linarith


/-! ## Analytic part -/

lemma norm_moment_integrand (z : ℂ) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ‖(s : ℂ) ^ k * Complex.exp (-(z * s))‖ = s ^ k * Real.exp (-z.re * s) := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs, Complex.norm_exp]
  congr 2
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma moment_integrable (z : ℂ) (hz : 0 < z.re) (k : ℕ) :
    IntegrableOn (fun s : ℝ => (s : ℂ) ^ k * Complex.exp (-(z * s))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k : ℝ)) (p := 1) (b := z.re)
    (by have := k.cast_nonneg (α := ℝ); linarith) one_pos hz
  refine Integrable.mono' h ?_ ?_
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    refine le_of_eq ?_
    rw [norm_moment_integrand z k (le_of_lt hs), Real.rpow_natCast, Real.rpow_one]

lemma moment (z : ℂ) (hz : 0 < z.re) (k : ℕ) :
    ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ k * Complex.exp (-(z * s)) = (k.factorial : ℂ) / z ^ (k + 1) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  induction k with
  | zero =>
    have h := integral_exp_mul_complex_Ioi (a := -z) (by simp; linarith) 0
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    simp only [neg_mul] at h
    rw [h]
    simp
  | succ k ih =>
    have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun s : ℝ => (s : ℂ) ^ (k + 1) * Complex.exp (-(z * s)))
        (((k : ℂ) + 1) * ((x : ℂ) ^ k * Complex.exp (-(z * x))) -
          z * ((x : ℂ) ^ (k + 1) * Complex.exp (-(z * x)))) x := by
      intro x _
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 x := by
        simpa using (hasDerivAt_id x).ofReal_comp
      have h2 := (h1.pow (k + 1)).mul ((h1.const_mul z).neg.cexp)
      refine h2.congr_deriv ?_
      simp only [Nat.add_sub_cancel, Pi.pow_apply, Pi.neg_apply]
      push_cast
      ring_nf
    have hi := ((moment_integrable z hz k).const_mul ((k : ℂ) + 1)).sub
      ((moment_integrable z hz (k + 1)).const_mul z)
    have ht : Tendsto (fun s : ℝ => (s : ℂ) ^ (k + 1) * Complex.exp (-(z * s))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k + 1 : ℕ) : ℝ) z.re hz
      simp only [Real.rpow_natCast] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with s hs
      rw [norm_moment_integrand z (k + 1) hs]
    have key := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht
    rw [integral_sub ((moment_integrable z hz k).const_mul _)
      ((moment_integrable z hz (k + 1)).const_mul _), integral_const_mul, integral_const_mul,
      ih] at key
    simp only [Complex.ofReal_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, zero_mul, sub_zero] at key
    rw [Nat.factorial_succ, Nat.cast_mul, eq_div_iff (pow_ne_zero _ hz0)]
    have hk : ((k.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    field_simp at key
    push_cast
    linear_combination (-1 : ℂ) * key

lemma h_integrable (n : ℕ) : IntegrableOn (fun s => Real.exp (-s) * p n s) (Ioi 0) := by
  have hk : ∀ k : ℕ, IntegrableOn (fun s : ℝ => s ^ k * Real.exp (-s)) (Ioi 0) := fun k => by
    have := integrableOn_rpow_mul_exp_neg_rpow (s := (k : ℝ)) (p := 1)
      (by have := k.cast_nonneg (α := ℝ); linarith) one_pos
    simpa only [Real.rpow_natCast, Real.rpow_one] using this
  have : (fun s => Real.exp (-s) * p n s) = fun s => ∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℝ) * (-1) ^ (n - k) * 2 ^ k / (k.factorial : ℝ)) * (s ^ k * Real.exp (-s)) := by
    ext s
    simp only [p, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [this]
  exact integrable_finsetSum _ fun k _ => (hk k).const_mul _

lemma laplace (n : ℕ) (u : ℝ) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-s) * p n s * Real.cos (u * s) =
      Real.cos ((1 + 2 * (n : ℝ)) * Real.arctan u) / Real.sqrt (1 + u ^ 2) := by
  set z : ℂ := 1 - u * Complex.I with hzdef
  have hz : 0 < z.re := by simp [hzdef]
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  let c : ℕ → ℂ := fun k => (n.choose k : ℂ) * (-1) ^ (n - k) * 2 ^ k / (k.factorial : ℂ)
  let g : ℝ → ℂ := fun s =>
    ∑ k ∈ Finset.range (n + 1), c k * ((s : ℂ) ^ k * Complex.exp (-(z * s)))
  have hg : Integrable g (volume.restrict (Ioi 0)) :=
    integrable_finsetSum _ fun k _ => (moment_integrable z hz k).const_mul _
  have hre : ∀ s : ℝ, (g s).re = Real.exp (-s) * p n s * Real.cos (u * s) := by
    intro s
    have he : Complex.exp (-(z * s)) =
        (Real.exp (-s) : ℂ) * Complex.exp ((u * s : ℝ) * Complex.I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      rw [hzdef]
      push_cast
      ring
    have hgs : g s = ((Real.exp (-s) * p n s : ℝ) : ℂ) * Complex.exp ((u * s : ℝ) * Complex.I) := by
      simp only [g, c, p, he]
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hgs, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hint : ∫ s in Ioi 0, g s = (1 + u * Complex.I) ^ n / z ^ (n + 1) := by
    simp only [g]
    rw [integral_finsetSum _ (fun k _ => (moment_integrable z hz k).const_mul _)]
    simp_rw [integral_const_mul, moment z hz]
    have h2 : (1 + u * Complex.I) = 2 + (-z) := by rw [hzdef]; ring
    rw [h2, add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hf : ((k.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    simp only [c, hm, Nat.add_sub_cancel_left]
    field_simp
    ring_nf
  have hr : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hr0 : ((Real.sqrt (1 + u ^ 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have h1 : (1 + u * Complex.I) =
      (Real.sqrt (1 + u ^ 2) : ℂ) * Complex.exp ((Real.arctan u : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arctan,
      Real.sin_arctan]
    push_cast
    field_simp
  have h1' : z =
      (Real.sqrt (1 + u ^ 2) : ℂ) * Complex.exp (-((Real.arctan u : ℂ) * Complex.I)) := by
    rw [show -((Real.arctan u : ℂ) * Complex.I) = ((-Real.arctan u : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_arctan, Real.sin_arctan, hzdef]
    push_cast
    field_simp
    ring
  have hpolar : (1 + u * Complex.I) ^ n / z ^ (n + 1) =
      Complex.exp (((1 + 2 * (n : ℝ)) * Real.arctan u : ℝ) * Complex.I) /
        (Real.sqrt (1 + u ^ 2) : ℝ) := by
    rw [h1, h1', mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hr0) (Complex.exp_ne_zero _)) hr0]
    have hE : Complex.exp (((1 + 2 * (n : ℝ)) * Real.arctan u : ℝ) * Complex.I) *
        Complex.exp (((n + 1 : ℕ) : ℂ) * -((Real.arctan u : ℂ) * Complex.I)) =
        Complex.exp ((n : ℂ) * ((Real.arctan u : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← hE]
    ring
  calc ∫ s in Ioi (0 : ℝ), Real.exp (-s) * p n s * Real.cos (u * s)
      = ∫ s in Ioi (0 : ℝ), RCLike.re (g s) := by
        congr 1; ext s; exact (hre s).symm
    _ = RCLike.re (∫ s in Ioi (0 : ℝ), g s) := integral_re hg
    _ = _ := by
        rw [hint, hpolar, RCLike.re_to_complex, Complex.div_ofReal_re,
          Complex.exp_ofReal_mul_I_re]

lemma cos_kernel {ε : ℝ} (hε : 0 < ε) (b : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(ε * t)) * Real.cos (b * t) = ε / (ε ^ 2 + b ^ 2) := by
  have ha : (-ε + b * Complex.I).re < 0 := by simp; linarith
  have hint := integrableOn_exp_mul_complex_Ioi ha 0
  have hval := integral_exp_mul_complex_Ioi ha 0
  have hre : ∀ t : ℝ, RCLike.re (Complex.exp ((-ε + b * Complex.I) * t)) =
      Real.exp (-(ε * t)) * Real.cos (b * t) := by
    intro t
    rw [RCLike.re_to_complex, show (-ε + b * Complex.I) * t =
      ((-(ε * t) : ℝ) : ℂ) + ((b * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  calc ∫ t in Ioi (0 : ℝ), Real.exp (-(ε * t)) * Real.cos (b * t)
      = ∫ t in Ioi (0 : ℝ), RCLike.re (Complex.exp ((-ε + b * Complex.I) * t)) := by
        congr 1; ext t; exact (hre t).symm
    _ = RCLike.re (∫ t in Ioi (0 : ℝ), Complex.exp ((-ε + b * Complex.I) * t)) :=
        integral_re hint
    _ = _ := by
        rw [hval, RCLike.re_to_complex]
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
        rw [neg_div, ← div_neg, neg_add, neg_neg, one_div, Complex.inv_re, Complex.normSq_apply]
        simp
        ring

lemma sinc_bound (b t : ℝ) (ht : 0 < t) : |Real.sin (b * t) / t| ≤ |b| := by
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
  calc |Real.sin (b * t)| ≤ |b * t| := Real.abs_sin_le_abs
    _ = |b| * t := by rw [abs_mul, abs_of_pos ht]

lemma sine_integrable {ε : ℝ} (hε : 0 < ε) (b : ℝ) :
    IntegrableOn (fun t => Real.exp (-(ε * t)) * (Real.sin (b * t) / t)) (Ioi 0) := by
  have h := (exp_neg_integrableOn_Ioi 0 hε).const_mul |b|
  refine Integrable.mono' h ?_ ?_
  · exact (Measurable.aestronglyMeasurable (by fun_prop))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_mul,
      mul_comm |b|]
    exact mul_le_mul_of_nonneg_left (sinc_bound b t ht) (Real.exp_pos _).le

lemma sine_kernel {ε : ℝ} (hε : 0 < ε) (b : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(ε * t)) * (Real.sin (b * t) / t) = Real.arctan (b / ε) := by
  have hD : ∀ b₀ : ℝ, HasDerivAt
      (fun b => ∫ t in Ioi (0 : ℝ), Real.exp (-(ε * t)) * (Real.sin (b * t) / t))
      (ε / (ε ^ 2 + b₀ ^ 2)) b₀ := by
    intro b₀
    have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
      (F := fun b t => Real.exp (-(ε * t)) * (Real.sin (b * t) / t))
      (F' := fun b t => Real.exp (-(ε * t)) * Real.cos (b * t))
      (bound := fun t => Real.exp (-ε * t)) (x₀ := b₀) (s := univ) univ_mem
      (Eventually.of_forall fun b => (sine_integrable hε b).aestronglyMeasurable)
      (sine_integrable hε b₀)
      (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun t => fun b _ => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_mul]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
      (exp_neg_integrableOn_Ioi 0 hε)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        intro b _
        have h := (((hasDerivAt_id b).mul_const t).sin.div_const t).const_mul
          (Real.exp (-(ε * t)))
        refine h.congr_deriv ?_
        have ht' : t ≠ 0 := (show (0 : ℝ) < t from ht).ne'
        rw [one_mul, mul_div_assoc, div_self ht', mul_one]
        rfl)
    rw [← cos_kernel hε b₀]
    exact this.2
  have hA : ∀ b₀ : ℝ, HasDerivAt (fun b => Real.arctan (b / ε)) (ε / (ε ^ 2 + b₀ ^ 2)) b₀ := by
    intro b₀
    have h := ((hasDerivAt_id b₀).div_const ε).arctan
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
  have hc := is_const_of_deriv_eq_zero (f := fun b =>
      (∫ t in Ioi (0 : ℝ), Real.exp (-(ε * t)) * (Real.sin (b * t) / t)) - Real.arctan (b / ε))
    (fun b => ((hD b).sub (hA b)).differentiableAt)
    (fun b => ((hD b).sub (hA b)).deriv.trans (sub_self _)) b 0
  simp only [zero_mul, Real.sin_zero, zero_div, mul_zero, integral_zero, Real.arctan_zero,
    sub_zero] at hc
  linarith


lemma F_bound (n : ℕ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    |F n x t| ≤ (2 + 2 / x) * (1 + t ^ 2)⁻¹ := by
  unfold F
  have hS1 : 1 ≤ Real.sqrt (1 + t ^ 2 * x ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg (t * x)]
  have hS2 : x * t ≤ Real.sqrt (1 + t ^ 2 * x ^ 2) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith
  set S := Real.sqrt (1 + t ^ 2 * x ^ 2)
  have hSpos : 0 < S := by linarith
  have hx2 : 2 / x * x = 2 := by field_simp
  have h2x : 0 ≤ 2 / x := by positivity
  have key : |Real.sin t| * (1 + t ^ 2) ≤ (2 + 2 / x) * (t * S) := by
    rcases le_total t 1 with h | h
    · have hs : |Real.sin t| ≤ t := by
        simpa [abs_of_pos ht] using Real.abs_sin_le_abs (x := t)
      calc |Real.sin t| * (1 + t ^ 2) ≤ t * (1 + t ^ 2) := by gcongr
        _ ≤ t * 2 := by gcongr; nlinarith
        _ ≤ 2 * (t * S) := by nlinarith
        _ ≤ (2 + 2 / x) * (t * S) := by gcongr; linarith
    · have hs := Real.abs_sin_le_one t
      calc |Real.sin t| * (1 + t ^ 2) ≤ 1 * (1 + t ^ 2) := by gcongr
        _ ≤ 2 / x * (t * (x * t)) := by
          rw [show 2 / x * (t * (x * t)) = (2 / x * x) * t ^ 2 by ring, hx2]; nlinarith
        _ ≤ 2 / x * (t * S) := by gcongr
        _ ≤ (2 + 2 / x) * (t * S) := by gcongr; linarith
  rw [abs_mul, abs_div, abs_of_pos (mul_pos ht hSpos)]
  calc |Real.sin t| / (t * S) * |Real.cos ((1 + 2 * (n : ℝ)) * Real.arctan (x * t))|
      ≤ |Real.sin t| / (t * S) * 1 := by gcongr; exact Real.abs_cos_le_one _
    _ ≤ (2 + 2 / x) * (1 + t ^ 2)⁻¹ := by
      rw [mul_one, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      exact key

lemma F_cont (n : ℕ) (x : ℝ) : ContinuousOn (F n x) (Ioi 0) := by
  intro t ht
  have ht' : (0 : ℝ) < t := ht
  apply ContinuousAt.continuousWithinAt
  unfold F
  apply ContinuousAt.mul
  · apply ContinuousAt.div (by fun_prop) (by fun_prop)
    positivity
  · fun_prop

lemma F_integrable (n : ℕ) {x : ℝ} (hx : 0 < x) : IntegrableOn (F n x) (Ioi 0) := by
  refine Integrable.mono' ((integrable_inv_one_add_sq.const_mul (2 + 2 / x)).integrableOn)
    ((F_cont n x).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  rw [Real.norm_eq_abs]
  exact F_bound n hx ht

lemma kern_int {ε : ℝ} (hε : 0 < ε) (b : ℝ) :
    IntegrableOn (fun t => Real.exp (-(ε * t)) * (Real.sin (b * t) / t)) (Ioi 0) := by
  have hI : IntegrableOn (fun t => |b| * Real.exp (-ε * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hε).const_mul _
  refine Integrable.mono' hI (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have ht' : (0 : ℝ) < t := ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos ht', neg_mul]
  have : |Real.sin (b * t)| / t ≤ |b| := by
    rw [div_le_iff₀ ht']
    calc |Real.sin (b * t)| ≤ |b * t| := Real.abs_sin_le_abs
      _ = |b| * t := by rw [abs_mul, abs_of_pos ht']
  calc Real.exp (-(ε * t)) * (|Real.sin (b * t)| / t) ≤ Real.exp (-(ε * t)) * |b| := by gcongr
    _ = _ := by ring

lemma kern_cos {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(ε * t)) * (Real.sin t / t) * Real.cos (c * t) = K ε c := by
  have h : ∀ t : ℝ, Real.exp (-(ε * t)) * (Real.sin t / t) * Real.cos (c * t) =
      (Real.exp (-(ε * t)) * (Real.sin ((1 + c) * t) / t) +
        Real.exp (-(ε * t)) * (Real.sin ((1 - c) * t) / t)) / 2 := by
    intro t
    rw [add_mul, sub_mul, one_mul, Real.sin_add, Real.sin_sub]; ring
  simp_rw [h]
  rw [integral_div, integral_add (kern_int hε _) (kern_int hε _), sine_kernel hε, sine_kernel hε]
  rfl

lemma damped_eq (n : ℕ) {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(ε * t)) * F n x t =
      ∫ s in Ioi (0 : ℝ), Real.exp (-s) * p n s * K ε (x * s) := by
  have hpm : Measurable (p n) := (p_cont n).measurable
  have hGint : Integrable (Function.uncurry fun t s => Real.exp (-(ε * t)) * (Real.sin t / t) *
        (Real.exp (-s) * p n s * Real.cos (x * t * s)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hmaj : Integrable (fun z : ℝ × ℝ => Real.exp (-(ε * z.1)) * |Real.exp (-z.2) * p n z.2|)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      refine Integrable.mul_prod (f := fun t => Real.exp (-(ε * t)))
        (g := fun s => |Real.exp (-s) * p n s|) ?_ ?_
      · have := exp_neg_integrableOn_Ioi 0 hε
        simp only [neg_mul] at this
        exact this
      · exact (h_integrable n).abs
    refine hmaj.mono' ?_ (Eventually.of_forall fun z => ?_)
    · apply Measurable.aestronglyMeasurable
      show Measurable fun z : ℝ × ℝ => Real.exp (-(ε * z.1)) * (Real.sin z.1 / z.1) *
        (Real.exp (-z.2) * p n z.2 * Real.cos (x * z.1 * z.2))
      fun_prop
    · obtain ⟨t, s⟩ := z
      simp only [Function.uncurry_apply_pair]
      rw [Real.norm_eq_abs,
        abs_mul (Real.exp (-(ε * t)) * (Real.sin t / t)) (Real.exp (-s) * p n s * Real.cos (x * t * s)),
        abs_mul (Real.exp (-(ε * t))) (Real.sin t / t),
        abs_mul (Real.exp (-s) * p n s) (Real.cos (x * t * s)), abs_of_pos (Real.exp_pos _)]
      have hB : |Real.sin t / t| ≤ 1 := by
        rw [abs_div]; exact div_le_one_of_le₀ Real.abs_sin_le_abs (abs_nonneg _)
      have hD := Real.abs_cos_le_one (x * t * s)
      calc Real.exp (-(ε * t)) * |Real.sin t / t| * (|Real.exp (-s) * p n s| * |Real.cos (x * t * s)|)
          ≤ Real.exp (-(ε * t)) * 1 * (|Real.exp (-s) * p n s| * 1) := by gcongr
        _ = _ := by ring
  have hL : ∀ t ∈ Ioi (0 : ℝ), Real.exp (-(ε * t)) * F n x t =
      ∫ s in Ioi (0 : ℝ), Real.exp (-(ε * t)) * (Real.sin t / t) *
        (Real.exp (-s) * p n s * Real.cos (x * t * s)) := by
    intro t ht
    rw [integral_const_mul, laplace n (x * t)]
    unfold F
    rw [mul_pow, mul_comm (x ^ 2) (t ^ 2)]
    ring
  have hR : ∀ s, ∫ t in Ioi (0 : ℝ), Real.exp (-(ε * t)) * (Real.sin t / t) *
        (Real.exp (-s) * p n s * Real.cos (x * t * s)) = Real.exp (-s) * p n s * K ε (x * s) := by
    intro s
    rw [← kern_cos hε (x * s), ← integral_const_mul]
    congr 1; funext t
    rw [show x * t * s = x * s * t by ring]; ring
  calc _ = ∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), Real.exp (-(ε * t)) * (Real.sin t / t) *
        (Real.exp (-s) * p n s * Real.cos (x * t * s)) := setIntegral_congr_fun measurableSet_Ioi hL
    _ = ∫ s in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), Real.exp (-(ε * t)) * (Real.sin t / t) *
        (Real.exp (-s) * p n s * Real.cos (x * t * s)) := integral_integral_swap hGint
    _ = _ := by congr 1; funext s; exact hR s

lemma lim_left (n : ℕ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε => ∫ t in Ioi (0 : ℝ), Real.exp (-(ε * t)) * F n x t) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (0 : ℝ), F n x t)) := by
  have hFi := F_integrable n hx
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖F n x t‖) ?_ ?_ hFi.norm ?_
  · exact Eventually.of_forall fun ε =>
      (Continuous.aestronglyMeasurable (by fun_prop)).mul hFi.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht' : (0 : ℝ) < t := ht
    rw [norm_mul]
    have : ‖Real.exp (-(ε * t))‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact neg_nonpos.2 (by positivity)
    calc _ ≤ 1 * ‖F n x t‖ := by gcongr
      _ = _ := one_mul _
  · refine Eventually.of_forall fun t => ?_
    have h := ((by fun_prop : Continuous fun ε : ℝ => Real.exp (-(ε * t)) * F n x t).tendsto
      0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h

lemma K_abs_le (ε b : ℝ) : |K ε b| ≤ Real.pi / 2 := by
  unfold K
  have h1 := Real.neg_pi_div_two_lt_arctan ((1 + b) / ε)
  have h2 := Real.arctan_lt_pi_div_two ((1 + b) / ε)
  have h3 := Real.neg_pi_div_two_lt_arctan ((1 - b) / ε)
  have h4 := Real.arctan_lt_pi_div_two ((1 - b) / ε)
  rw [abs_le]; constructor <;> linarith

lemma div_tendsto_top {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε : ℝ => a / ε) (𝓝[>] 0) atTop := by
  simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop ha

lemma div_tendsto_bot {a : ℝ} (ha : a < 0) :
    Tendsto (fun ε : ℝ => a / ε) (𝓝[>] 0) atBot := by
  simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg ha

lemma K_tendsto_pos {c : ℝ} (h1 : 0 < 1 + c) (h2 : 0 < 1 - c) :
    Tendsto (fun ε => K ε c) (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  have hA := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have h : Tendsto (fun ε => (Real.arctan ((1 + c) / ε) + Real.arctan ((1 - c) / ε)) / 2)
      (𝓝[>] 0) (𝓝 ((Real.pi / 2 + Real.pi / 2) / 2)) :=
    ((hA.comp (div_tendsto_top h1)).add (hA.comp (div_tendsto_top h2))).div_const 2
  rw [show (Real.pi / 2 + Real.pi / 2) / 2 = Real.pi / 2 by ring] at h
  exact h

lemma K_tendsto_neg {c : ℝ} (h1 : 0 < 1 + c) (h2 : 1 - c < 0) :
    Tendsto (fun ε => K ε c) (𝓝[>] 0) (𝓝 0) := by
  have hA := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hB := Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
  have h : Tendsto (fun ε => (Real.arctan ((1 + c) / ε) + Real.arctan ((1 - c) / ε)) / 2)
      (𝓝[>] 0) (𝓝 ((Real.pi / 2 + -(Real.pi / 2)) / 2)) :=
    ((hA.comp (div_tendsto_top h1)).add (hB.comp (div_tendsto_bot h2))).div_const 2
  rw [show (Real.pi / 2 + -(Real.pi / 2)) / 2 = 0 by ring] at h
  exact h

lemma lim_right (n : ℕ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε => ∫ s in Ioi (0 : ℝ), Real.exp (-s) * p n s * K ε (x * s)) (𝓝[>] 0)
      (𝓝 (Real.pi / 2 * ∫ s in (0 : ℝ)..(1 / x), Real.exp (-s) * p n s)) := by
  have hval : ∫ s in Ioi (0 : ℝ), (Iio (1 / x)).indicator
      (fun s => Real.pi / 2 * (Real.exp (-s) * p n s)) s =
      Real.pi / 2 * ∫ s in (0 : ℝ)..(1 / x), Real.exp (-s) * p n s := by
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_const_mul,
      intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
  rw [← hval]
  have hI := h_integrable n
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s => Real.pi / 2 * ‖Real.exp (-s) * p n s‖) ?_ ?_ (hI.norm.const_mul _) ?_
  · refine Eventually.of_forall fun ε => hI.aestronglyMeasurable.mul ?_
    apply Continuous.aestronglyMeasurable
    unfold K; fun_prop
  · refine Eventually.of_forall fun _ => Eventually.of_forall fun s => ?_
    rw [norm_mul, mul_comm]
    gcongr
    rw [Real.norm_eq_abs]; exact K_abs_le _ _
  · have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 1 / x := by
      simpa using measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) (1 / x))
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hne] with s hs hs'
    have hs0 : 0 < s := hs
    rcases lt_or_gt_of_ne hs' with h | h
    · have hxs : x * s < 1 := by rw [lt_div_iff₀ hx] at h; linarith
      rw [Set.indicator_of_mem (show s ∈ Iio (1 / x) from h)]
      convert (tendsto_const_nhds (x := Real.exp (-s) * p n s)).mul
        (K_tendsto_pos (c := x * s) (by positivity) (by linarith)) using 2
      ring
    · have hxs : 1 < x * s := by rw [div_lt_iff₀ hx] at h; linarith
      rw [Set.indicator_of_notMem (show s ∉ Iio (1 / x) from not_lt.2 h.le)]
      simpa using (tendsto_const_nhds (x := Real.exp (-s) * p n s)).mul
        (K_tendsto_neg (c := x * s) (by positivity) (by linarith))

lemma main_eq (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), F n x t = Real.pi / 2 * ∫ s in (0 : ℝ)..(1 / x), Real.exp (-s) * p n s :=
  tendsto_nhds_unique (lim_left n hx)
    ((lim_right n hx).congr' (eventually_nhdsWithin_of_forall fun ε hε =>
      (damped_eq n hx hε).symm))

end M243

theorem OMA.solution : type_of% @OMA.S_mo_243820.main := by
  intro n x hx
  have h := M243.main_eq n hx
  unfold M243.F at h
  rw [h, ← mul_assoc, div_mul_div_comm, mul_comm 2 Real.pi,
    div_self (mul_ne_zero Real.pi_ne_zero two_ne_zero), one_mul]
  exact M243.tail_lt n (one_div_pos.mpr hx)
