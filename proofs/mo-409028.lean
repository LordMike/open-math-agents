import OMAStatements.S_mo_409028

-- Credit: @LordMike. Shortened from the merged proof.
open OMA.S_mo_409028 Finset Complex

namespace OMA.P_mo_409028

lemma exp_I_mul_real (x : ℝ) :
    exp (I * (x : ℂ)) = (Real.cos x : ℂ) + I * (Real.sin x : ℂ) := by
  rw [mul_comm, exp_mul_I]
  simp [ofReal_cos, ofReal_sin, mul_comm]

lemma prod_exp_sum {N : ℕ} (θ : Fin N → ℝ) (s : Finset (Fin N)) :
    ∏ j ∈ s, ((Real.cos (θ j) : ℂ) + I * (Real.sin (θ j) : ℂ)) =
      exp (I * ((∑ j ∈ s, θ j : ℝ) : ℂ)) := by
  have h1 : ∀ j ∈ s, ((Real.cos (θ j) : ℂ) + I * (Real.sin (θ j) : ℂ)) =
      exp (I * (θ j : ℂ)) := fun j _ => (exp_I_mul_real (θ j)).symm
  rw [prod_congr rfl h1, ← exp_sum, ← mul_sum, ofReal_sum]

lemma prod_expand {N : ℕ} (θ : Fin N → ℝ) :
    ∏ j : Fin N, (I * (Real.sin (θ j) : ℂ) + (Real.cos (θ j) : ℂ)) =
      ∑ A : Finset (Fin N), I ^ A.card * (P θ A : ℂ) := by
  rw [prod_add]
  rw [powerset_univ]
  refine sum_congr rfl fun A _ => ?_
  rw [prod_mul_distrib, prod_const]
  have hcompl : (univ : Finset (Fin N)) \ A = Aᶜ := by
    ext x; simp
  rw [hcompl, P]
  push_cast
  ring

lemma sum_card_mul_expand {N : ℕ} (θ : Fin N → ℝ) :
    ∑ A : Finset (Fin N), (A.card : ℂ) * I ^ A.card * (P θ A : ℂ) =
      ∑ k : Fin N, (I * (Real.sin (θ k) : ℂ)) *
        ∏ j ∈ univ.erase k, (I * (Real.sin (θ j) : ℂ) + (Real.cos (θ j) : ℂ)) := by
  have h1 : ∀ A : Finset (Fin N),
      (A.card : ℂ) * I ^ A.card * (P θ A : ℂ) =
        ∑ k ∈ A, I ^ A.card * (P θ A : ℂ) := by
    intro A
    rw [sum_const, nsmul_eq_mul, mul_assoc]
  simp_rw [h1]
  trans ∑ A : Finset (Fin N), ∑ k : Fin N,
      if k ∈ A then I ^ A.card * (P θ A : ℂ) else 0
  · refine sum_congr rfl fun A _ => ?_
    rw [← sum_filter]
    congr 1
    ext k; simp
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [prod_add, mul_sum]
  rw [← sum_filter]
  refine sum_bij (fun A hA => A.erase k) ?_ ?_ ?_ ?_
  · intro A hA
    rw [mem_powerset]
    intro x hx
    simp only [mem_erase] at hx ⊢
    exact ⟨hx.1, mem_univ x⟩
  · intro A₁ hA₁ A₂ hA₂ heq
    simp at hA₁ hA₂
    have := congr_arg (insert k) heq
    rwa [insert_erase hA₁, insert_erase hA₂] at this
  · intro B hB
    rw [mem_powerset] at hB
    refine ⟨insert k B, ?_, ?_⟩
    · simp
    · have hk : k ∉ B := fun h => (mem_erase.mp (hB h)).1 rfl
      exact erase_insert hk
  · intro A hA
    simp at hA
    have hcard : A.card = (A.erase k).card + 1 := (card_erase_add_one hA).symm
    have hsin : (∏ j ∈ A, (Real.sin (θ j) : ℂ)) =
        (Real.sin (θ k) : ℂ) * ∏ j ∈ A.erase k, (Real.sin (θ j) : ℂ) :=
      (mul_prod_erase A (fun j => (Real.sin (θ j) : ℂ)) hA).symm
    have hdiff : (univ.erase k) \ (A.erase k) = Aᶜ := by
      ext x
      simp only [mem_sdiff, mem_erase, mem_univ, and_true, mem_compl]
      constructor
      · rintro ⟨hxk, hnot⟩ hxA
        exact hnot ⟨hxk, hxA⟩
      · intro hxA
        refine ⟨?_, fun h => hxA h.2⟩
        rintro rfl
        exact hxA hA
    rw [prod_mul_distrib, prod_const, hdiff, P]
    simp only [ofReal_mul, ofReal_prod]
    rw [hcard, pow_succ, hsin]
    ring

lemma prod_erase_eq {N : ℕ} (θ : Fin N → ℝ) (hsum : ∑ i, θ i = Real.pi) (k : Fin N) :
    ∏ j ∈ univ.erase k, (I * (Real.sin (θ j) : ℂ) + (Real.cos (θ j) : ℂ)) =
      -(Real.cos (θ k) : ℂ) + I * (Real.sin (θ k) : ℂ) := by
  have hcomm : ∀ j ∈ univ.erase k,
      I * (Real.sin (θ j) : ℂ) + (Real.cos (θ j) : ℂ) =
        (Real.cos (θ j) : ℂ) + I * (Real.sin (θ j) : ℂ) := fun j _ => add_comm _ _
  rw [prod_congr rfl hcomm, prod_exp_sum]
  have hsum_erase : ∑ j ∈ univ.erase k, θ j = Real.pi - θ k := by
    have := add_sum_erase univ θ (mem_univ k)
    linarith
  rw [hsum_erase, exp_I_mul_real]
  simp [Real.cos_pi_sub, Real.sin_pi_sub]

lemma I_pow_re (n : ℕ) :
    (I ^ n).re = if Even n then (-1 : ℝ) ^ (n / 2) else 0 := by
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · simp [pow_mul]; norm_cast
  · simp [pow_succ, pow_mul]; norm_cast

lemma I_pow_im (n : ℕ) :
    (I ^ n).im = if Odd n then (-1 : ℝ) ^ ((n - 1) / 2) else 0 := by
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · rw [pow_mul, I_sq]; norm_cast; simp
  · simp [pow_succ, pow_mul]; norm_cast

end OMA.P_mo_409028

theorem OMA.solution : type_of% @OMA.S_mo_409028.main := by
  intro N θ hsum
  have hG1 : ∑ A : Finset (Fin N), I ^ A.card * (P θ A : ℂ) = -1 := by
    rw [← OMA.P_mo_409028.prod_expand]
    have hcomm : ∀ j ∈ (univ : Finset (Fin N)),
        I * (Real.sin (θ j) : ℂ) + (Real.cos (θ j) : ℂ) =
          (Real.cos (θ j) : ℂ) + I * (Real.sin (θ j) : ℂ) := fun j _ => add_comm _ _
    rw [prod_congr rfl hcomm, OMA.P_mo_409028.prod_exp_sum, hsum, OMA.P_mo_409028.exp_I_mul_real]
    simp
  have hG'1 : ∑ A : Finset (Fin N), (A.card : ℂ) * I ^ A.card * (P θ A : ℂ) =
      ∑ k : Fin N, (-(Real.sin (θ k) ^ 2 : ℂ) - I * ((Real.sin (θ k) * Real.cos (θ k) : ℝ) : ℂ)) := by
    rw [OMA.P_mo_409028.sum_card_mul_expand]
    refine sum_congr rfl fun k _ => ?_
    rw [OMA.P_mo_409028.prod_erase_eq θ hsum k]
    simp only [ofReal_mul]
    linear_combination (Real.sin (θ k) : ℂ) ^ 2 * I_mul_I
  constructor
  · have hdiff : ∑ A : Finset (Fin N), ((A.card : ℂ) - 1) * I ^ A.card * (P θ A : ℂ) =
        ∑ k : Fin N, (-(Real.sin (θ k) ^ 2 : ℂ) - I * ((Real.sin (θ k) * Real.cos (θ k) : ℝ) : ℂ)) + 1 := by
      have hsplit : ∀ A : Finset (Fin N),
          ((A.card : ℂ) - 1) * I ^ A.card * (P θ A : ℂ) =
            (A.card : ℂ) * I ^ A.card * (P θ A : ℂ) - I ^ A.card * (P θ A : ℂ) := by
        intro A; ring
      simp_rw [hsplit]
      rw [sum_sub_distrib, hG'1, hG1]
      ring
    have him := congr_arg im hdiff
    simp only [im_sum, add_im, one_im, add_zero] at him
    have hrhs : ∑ k : Fin N, (-(Real.sin (θ k) ^ 2 : ℂ) -
        I * ((Real.sin (θ k) * Real.cos (θ k) : ℝ) : ℂ)).im =
        -((1 / 2 : ℝ) * ∑ k : Fin N, Real.sin (2 * θ k)) := by
      rw [mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun k _ => ?_
      have hsq : ((Real.sin (θ k) : ℂ) ^ 2) = (((Real.sin (θ k) ^ 2 : ℝ) : ℂ)) := by
        rw [ofReal_pow]
      rw [hsq, Real.sin_two_mul]
      simp only [sub_im, neg_im, ofReal_im, ofReal_re,
        neg_zero, mul_im, I_re, I_im, zero_mul, one_mul, zero_sub]
      ring
    have hlhs : ∑ A : Finset (Fin N), (((A.card : ℂ) - 1) * I ^ A.card * (P θ A : ℂ)).im =
        -f3 θ := by
      rw [f3, ← sum_neg_distrib]
      rw [← sum_filter_add_sum_filter_not univ (fun A : Finset (Fin N) => Odd A.card ∧ 3 ≤ A.card)]
      have hzero : ∑ A ∈ univ.filter (fun A : Finset (Fin N) => ¬(Odd A.card ∧ 3 ≤ A.card)),
          (((A.card : ℂ) - 1) * I ^ A.card * (P θ A : ℂ)).im = 0 := by
        refine sum_eq_zero fun A hA => ?_
        simp only [mem_filter, mem_univ, true_and] at hA
        have hcast : ((A.card : ℂ) - 1) = (((A.card : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, mul_assoc, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
          mul_im, ofReal_re, ofReal_im, mul_zero, zero_add,
          OMA.P_mo_409028.I_pow_im]
        by_cases hodd : Odd A.card
        · rw [if_pos hodd]
          have hle : ¬ 3 ≤ A.card := fun h => hA ⟨hodd, h⟩
          rcases hodd with ⟨m, hm⟩
          have h1 : A.card = 1 := by omega
          simp [h1]
        · rw [if_neg hodd]
          ring
      rw [hzero, add_zero]
      refine sum_congr rfl fun A hA => ?_
      simp only [mem_filter, mem_univ, true_and] at hA
      have hcast : ((A.card : ℂ) - 1) = (((A.card : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, mul_assoc, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
        mul_im, ofReal_re, ofReal_im, mul_zero, zero_add,
        OMA.P_mo_409028.I_pow_im, if_pos hA.1]
      have hpow : (A.card - 1) / 2 = (A.card - 3) / 2 + 1 := by
        rcases hA.1 with ⟨m, hm⟩
        have := hA.2
        omega
      rw [hpow, pow_succ]
      ring
    rw [hlhs, hrhs] at him
    linarith
  · have hre := congr_arg re hG'1
    simp only [re_sum] at hre
    have hrhs : ∑ k : Fin N, (-(Real.sin (θ k) ^ 2 : ℂ) -
        I * ((Real.sin (θ k) * Real.cos (θ k) : ℝ) : ℂ)).re =
        -∑ k : Fin N, Real.sin (θ k) ^ 2 := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun k _ => ?_
      have hsq : ((Real.sin (θ k) : ℂ) ^ 2) = (((Real.sin (θ k) ^ 2 : ℝ) : ℂ)) := by
        rw [ofReal_pow]
      rw [hsq]
      simp only [sub_re, neg_re, ofReal_re, ofReal_im,
        mul_re, I_re, I_im]
      ring
    have hlhs : ∑ A : Finset (Fin N), ((A.card : ℂ) * I ^ A.card * (P θ A : ℂ)).re =
        -f2 θ := by
      rw [f2, ← sum_neg_distrib]
      rw [← sum_filter_add_sum_filter_not univ (fun A : Finset (Fin N) => Even A.card ∧ 2 ≤ A.card)]
      have hzero : ∑ A ∈ univ.filter (fun A : Finset (Fin N) => ¬(Even A.card ∧ 2 ≤ A.card)),
          ((A.card : ℂ) * I ^ A.card * (P θ A : ℂ)).re = 0 := by
        refine sum_eq_zero fun A hA => ?_
        simp only [mem_filter, mem_univ, true_and] at hA
        have hcast : (A.card : ℂ) = ((A.card : ℝ) : ℂ) := by norm_cast
        rw [hcast, mul_assoc, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
          mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
          OMA.P_mo_409028.I_pow_re]
        by_cases hev : Even A.card
        · rw [if_pos hev]
          have hle : ¬ 2 ≤ A.card := fun h => hA ⟨hev, h⟩
          rcases hev with ⟨m, hm⟩
          have h0 : A.card = 0 := by omega
          simp [h0]
        · rw [if_neg hev]
          ring
      rw [hzero, add_zero]
      refine sum_congr rfl fun A hA => ?_
      simp only [mem_filter, mem_univ, true_and] at hA
      have hcast : (A.card : ℂ) = ((A.card : ℝ) : ℂ) := by norm_cast
      rw [hcast, mul_assoc, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
        OMA.P_mo_409028.I_pow_re, if_pos hA.1]
      have hpow : A.card / 2 = (A.card - 2) / 2 + 1 := by
        rcases hA.1 with ⟨m, hm⟩
        have := hA.2
        omega
      rw [hpow, pow_succ]
      ring
    rw [hlhs, hrhs] at hre
    linarith
