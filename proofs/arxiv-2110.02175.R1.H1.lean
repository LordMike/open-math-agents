import OMAReductions.R_arxiv_2110_02175_R1
-- Step arxiv-2110.02175.R1.H1: hypothesis H1 of reduction arxiv-2110.02175.R1
-- Credit: Opus research team (Left to Solve), claude-opus-5-5. Count of fixed-point-free involutions via
-- Equiv.Perm.card_of_cycleType_mul_eq; the family is the Young-subgroup orbit fixing the first 2t vertices.
open OMA.S_arxiv_2110_02175
namespace OMA.PM2110

section CountPart
open Equiv.Perm Finset

theorem fpf_iff_cycleType {α : Type} [Fintype α] [DecidableEq α] (n : ℕ)
    (h : Fintype.card α = 2 * n) (σ : Equiv.Perm α) :
    (σ * σ = 1 ∧ ∀ x, σ x ≠ x) ↔ σ.cycleType = Multiset.replicate n 2 := by
  have h2 : σ * σ = 1 ↔ σ ^ 2 = 1 := by rw [pow_two]
  constructor
  · rintro ⟨h1, h3⟩
    have hp : ∀ c ∈ σ.cycleType, c = 2 := by
      have := (pow_prime_eq_one_iff (σ := σ) (p := 2)).1 (h2.1 h1)
      exact this
    have hs : σ.support = Finset.univ := by
      ext x; simp [Equiv.Perm.mem_support, h3 x]
    have hsum := σ.sum_cycleType
    rw [hs, Finset.card_univ, h] at hsum
    have hr := Multiset.eq_replicate_of_mem hp
    rw [hr, Multiset.sum_replicate, smul_eq_mul] at hsum
    have : Multiset.card σ.cycleType = n := by omega
    rw [hr, this]
  · intro hc
    have hp : σ ^ 2 = 1 := by
      refine (pow_prime_eq_one_iff (σ := σ) (p := 2)).2 ?_
      intro c hc1
      rw [hc] at hc1
      exact Multiset.eq_of_mem_replicate hc1
    refine ⟨h2.2 hp, ?_⟩
    have hsum := σ.sum_cycleType
    rw [hc, Multiset.sum_replicate, smul_eq_mul] at hsum
    have hs : σ.support = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [← hsum, h]; ring
    intro x
    have : x ∈ σ.support := by rw [hs]; exact Finset.mem_univ x
    exact (Equiv.Perm.mem_support.1 this)

theorem card_fpf_invol (α : Type) [Fintype α] [DecidableEq α] (n : ℕ) (h : Fintype.card α = 2 * n) :
    (Finset.univ.filter (fun σ : Equiv.Perm α => σ * σ = 1 ∧ ∀ x, σ x ≠ x)).card =
      Nat.doubleFactorial (2 * n - 1) := by
  have e : (Finset.univ.filter (fun σ : Equiv.Perm α => σ * σ = 1 ∧ ∀ x, σ x ≠ x)) =
      Finset.univ.filter (fun σ : Equiv.Perm α => σ.cycleType = Multiset.replicate n 2) := by
    apply Finset.filter_congr
    intro σ _
    exact fpf_iff_cycleType n h σ
  rw [e]
  have key := Equiv.Perm.card_of_cycleType_mul_eq α (Multiset.replicate n 2)
  have hcond : (Multiset.replicate n 2).sum ≤ Fintype.card α ∧
      ∀ a ∈ Multiset.replicate n 2, 2 ≤ a := by
    refine ⟨by simp [h, Multiset.sum_replicate, mul_comm], ?_⟩
    intro a ha
    rw [Multiset.eq_of_mem_replicate ha]
  rw [if_pos hcond] at key
  have hsum : (Multiset.replicate n 2).sum = 2 * n := by
    simp [Multiset.sum_replicate, mul_comm]
  have hprod : (Multiset.replicate n 2).prod = 2 ^ n := by
    simp [Multiset.prod_replicate]
  have hden : ∏ m ∈ (Multiset.replicate n 2).toFinset, ((Multiset.replicate n 2).count m).factorial
      = n.factorial := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Multiset.toFinset_replicate, if_neg hn.ne']
      simp
  rw [hsum, hprod, hden, h, Nat.sub_self, Nat.factorial_zero, one_mul] at key
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using key
  · have hf : (2 * n).factorial = Nat.doubleFactorial (2 * n) * Nat.doubleFactorial (2 * n - 1) := by
      have := Nat.factorial_eq_mul_doubleFactorial (2 * n - 1)
      rwa [Nat.sub_add_cancel (by omega)] at this
    rw [hf, Nat.doubleFactorial_two_mul] at key
    have hpos : 0 < 2 ^ n * n.factorial := by positivity
    exact Nat.eq_of_mul_eq_mul_right hpos (key.trans (mul_comm _ _))

end CountPart

theorem card_split (α : Type) [Fintype α] [DecidableEq α] (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun σ : Equiv.Perm α =>
        (σ * σ = 1 ∧ ∀ x, σ x ≠ x) ∧ ∀ x, p x → p (σ x))).card
      = (Finset.univ.filter (fun σ : Equiv.Perm {x // p x} => σ * σ = 1 ∧ ∀ x, σ x ≠ x)).card
        * (Finset.univ.filter (fun σ : Equiv.Perm {x // ¬ p x} => σ * σ = 1 ∧ ∀ x, σ x ≠ x)).card := by
  rw [← Finset.card_product]
  symm
  refine Finset.card_nbij (fun a => Equiv.Perm.subtypeCongr a.1 a.2) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hab
    simp only [Finset.coe_filter, Finset.coe_product, Set.mem_prod, Set.mem_ofPred_eq,
      Finset.mem_univ, true_and] at hab ⊢
    obtain ⟨⟨ha1, ha2⟩, hb1, hb2⟩ := hab
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have h1 : Equiv.Perm.subtypeCongr a b * Equiv.Perm.subtypeCongr a b
          = Equiv.Perm.subtypeCongr (a * a) (b * b) :=
        ((Equiv.Perm.subtypeCongrHom p).map_mul (a, b) (a, b)).symm
      rw [h1, ha1, hb1]
      exact Equiv.Perm.subtypeCongr.refl
    · intro x
      by_cases hx : p x
      · rw [Equiv.Perm.subtypeCongr.left_apply _ _ hx]
        intro h
        exact ha2 ⟨x, hx⟩ (Subtype.ext h)
      · rw [Equiv.Perm.subtypeCongr.right_apply _ _ hx]
        intro h
        exact hb2 ⟨x, hx⟩ (Subtype.ext h)
    · intro x hx
      rw [Equiv.Perm.subtypeCongr.left_apply _ _ hx]
      exact (a ⟨x, hx⟩).2
  · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
    exact Equiv.Perm.subtypeCongrHom_injective p (a₁ := (a, b)) (a₂ := (a', b')) h
  · intro σ hσ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    obtain ⟨⟨h1, h2⟩, h3⟩ := hσ
    have he : ∀ x, σ (σ x) = x := by
      intro x
      have := congrArg (fun f : Equiv.Perm α => f x) h1
      simpa using this
    have hiff : ∀ x, p x ↔ p (σ x) := by
      intro x
      refine ⟨h3 x, fun hy => ?_⟩
      have := h3 _ hy
      rwa [he] at this
    have hiff' : ∀ x, ¬ p x ↔ ¬ p (σ x) := fun x => not_congr (hiff x)
    refine ⟨(σ.subtypePerm (fun x => (hiff x).symm), σ.subtypePerm (fun x => (hiff' x).symm)), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · ext x; simp [he]
      · intro x h; exact h2 x (congrArg Subtype.val h)
      · ext x; simp [he]
      · intro x h; exact h2 x (congrArg Subtype.val h)
    · ext x
      by_cases hx : p x
      · rw [Equiv.Perm.subtypeCongr.left_apply _ _ hx]; rfl
      · rw [Equiv.Perm.subtypeCongr.right_apply _ _ hx]; rfl

theorem exists_family (t k : ℕ) (ht : 1 ≤ t) (hk : 2 * t ≤ k) :
    ∃ F : Finset (Equiv.Perm (Fin (2 * k))),
      (∀ σ ∈ F, IsPerfectMatching σ) ∧
      (∀ σ ∈ F, ∀ τ ∈ F, SetwiseIntersecting t σ τ) ∧
      F.card = Nat.doubleFactorial (2 * t - 1) * Nat.doubleFactorial (2 * k - 2 * t - 1) := by
  let S0 : Finset (Fin (2 * k)) := Finset.univ.filter (fun x => x.val < 2 * t)
  have hS0 : S0.card = 2 * t := by
    have := Fin.card_filter_val_lt (n := 2 * k) (m := 2 * t)
    simp only [S0]
    rw [this]; omega
  have hc1 : Fintype.card {x // x ∈ S0} = 2 * t := by rw [Fintype.card_coe, hS0]
  have hc2 : Fintype.card {x // x ∉ S0} = 2 * (k - t) := by
    rw [Fintype.card_subtype_compl, hc1, Fintype.card_fin]; omega
  refine ⟨Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * k)) =>
      (σ * σ = 1 ∧ ∀ x, σ x ≠ x) ∧ ∀ x, x ∈ S0 → σ x ∈ S0), ?_, ?_, ?_⟩
  · intro σ hσ
    exact (Finset.mem_filter.mp hσ).2.1
  · intro σ hσ τ hτ
    exact ⟨S0, hS0, (Finset.mem_filter.mp hσ).2.2, (Finset.mem_filter.mp hτ).2.2⟩
  · have key := card_split (Fin (2 * k)) (fun x => x ∈ S0)
    convert key.trans ?_
    have e1 := card_fpf_invol {x // x ∈ S0} t hc1
    have e2 := card_fpf_invol {x // x ∉ S0} (k - t) hc2
    have e3 : 2 * k - 2 * t - 1 = 2 * (k - t) - 1 := by omega
    rw [e3]
    convert congrArg₂ (· * ·) e1 e2

end OMA.PM2110

theorem OMA.solution : OMA.R_arxiv_2110_02175_R1.H1 := fun t k ht hk => OMA.PM2110.exists_family t k ht hk
