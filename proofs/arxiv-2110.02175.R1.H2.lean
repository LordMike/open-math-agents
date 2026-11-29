import OMAReductions.R_arxiv_2110_02175_R1
-- Step arxiv-2110.02175.R1.H2: hypothesis H2 of reduction arxiv-2110.02175.R1
-- Credit: Opus research team (Left to Solve), claude-opus-5-5. Clique-coclique bound (Godsil-Meagher,
-- arXiv:1506.08770 Thm 2.1/3.3): a round-robin 1-factorization is a clique of 2k-1 matchings; averaging
-- over conjugates gives |F| (2k-1) <= (2k-1)!!.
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

/-- Round robin: vertex m is infinity, matching i pairs infinity with i and x with 2i - x mod m. -/
def rrg (m i x : ℕ) : ℕ :=
  if x = m then i else if x = i then m else
  if 2 * i + m - x < m then 2 * i + m - x
  else if 2 * i + m - x < 2 * m then 2 * i + m - x - m else 2 * i + m - x - 2 * m

theorem rrg_le (m i x : ℕ) (hi : i < m) (hx : x ≤ m) : rrg m i x ≤ m := by
  unfold rrg; split_ifs <;> omega

theorem rrg_inv (m i x : ℕ) (hi : i < m) (hx : x ≤ m) : rrg m i (rrg m i x) = x := by
  unfold rrg; split_ifs <;> omega

theorem rrg_inj (m i j x : ℕ) (hi : i < m) (hj : j < m) (hx : x ≤ m) (hm : m % 2 = 1)
    (h : rrg m i x = rrg m j x) : i = j := by
  unfold rrg at h; split_ifs at h <;> omega

def rrperm (k : ℕ) (i : ℕ) : Equiv.Perm (Fin (2 * k)) :=
  if hi : i < 2 * k - 1 then
    Function.Involutive.toPerm
      (fun x => ⟨rrg (2 * k - 1) i x.val, by
        have := rrg_le (2 * k - 1) i x.val hi (by omega)
        omega⟩)
      (by
        intro x
        apply Fin.ext
        exact rrg_inv (2 * k - 1) i x.val hi (by omega))
  else 1

theorem rrperm_apply (k i : ℕ) (hk : 1 ≤ k) (hi : i < 2 * k - 1) (x : Fin (2 * k)) :
    ((rrperm k i) x).val = rrg (2 * k - 1) i x.val := by
  unfold rrperm
  rw [dif_pos hi]
  rfl

theorem exists_factorization (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : Finset (Equiv.Perm (Fin (2 * k))), C.card = 2 * k - 1 ∧
      (∀ c ∈ C, c * c = 1 ∧ ∀ x, c x ≠ x) ∧
      (∀ c ∈ C, ∀ d ∈ C, c ≠ d → ∀ x, c x ≠ d x) := by
  have hm : (2 * k - 1) % 2 = 1 := by omega
  have hinj : ∀ i j : Fin (2 * k - 1), ∀ x : Fin (2 * k),
      rrperm k i.val x = rrperm k j.val x → i = j := by
    intro i j x h
    have h1 := rrperm_apply k i.val hk i.isLt x
    have h2 := rrperm_apply k j.val hk j.isLt x
    have : rrg (2 * k - 1) i.val x.val = rrg (2 * k - 1) j.val x.val := by
      rw [← h1, ← h2, h]
    exact Fin.ext (rrg_inj _ _ _ _ i.isLt j.isLt (by omega) hm this)
  refine ⟨Finset.univ.image (fun i : Fin (2 * k - 1) => rrperm k i.val), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i j h
    have x : Fin (2 * k) := ⟨0, by omega⟩
    exact hinj i j x (congrFun (congrArg DFunLike.coe h) x)
  · intro c hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hc
    constructor
    · ext x
      have h1 := rrperm_apply k i.val hk i.isLt x
      have h2 := rrperm_apply k i.val hk i.isLt (rrperm k i.val x)
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.coe_one, id_eq]
      rw [h2, h1]
      exact rrg_inv _ _ _ i.isLt (by omega)
    · intro x hx
      have h1 := rrperm_apply k i.val hk i.isLt x
      rw [hx] at h1
      unfold rrg at h1
      have := x.isLt
      have := i.isLt
      split_ifs at h1 <;> omega
  · intro c hc d hd hcd x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hd
    exact hcd (by rw [hinj i j x hx])


theorem inter_one {k : ℕ} (σ τ : Equiv.Perm (Fin (2 * k))) (hσ : IsPerfectMatching σ)
    (hτ : IsPerfectMatching τ) (h : SetwiseIntersecting 1 σ τ) : ∃ x, σ x = τ x := by
  obtain ⟨S, hS, h1, h2⟩ := h
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (by omega : S.card = 2)
  have ha : a ∈ ({a, b} : Finset (Fin (2 * k))) := by simp
  have e1 : σ a = b := by
    have := h1 a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h
    · exact absurd h (hσ.2 a)
    · exact h
  have e2 : τ a = b := by
    have := h2 a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h
    · exact absurd h (hτ.2 a)
    · exact h
  exact ⟨a, e1.trans e2.symm⟩

theorem conj_mem {α : Type} [Fintype α] [DecidableEq α] (E : Finset (Equiv.Perm α))
    (hE : ∀ σ, σ ∈ E ↔ (σ * σ = 1 ∧ ∀ x, σ x ≠ x))
    (g σ : Equiv.Perm α) (h : σ ∈ E) : g * σ * g⁻¹ ∈ E := by
  rw [hE] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun x hx => ?_⟩
  · calc g * σ * g⁻¹ * (g * σ * g⁻¹) = g * (σ * σ) * g⁻¹ := by group
      _ = 1 := by rw [h1]; group
  · apply h2 (g⁻¹ x)
    have := congrArg (fun y => g⁻¹ y) hx
    simpa [Equiv.Perm.mul_apply] using this

theorem fib_le {α : Type} [Fintype α] [DecidableEq α] (σ σ' c c' a b : Equiv.Perm α)
    (ha : a * σ * a⁻¹ = σ') (hb : b * c * b⁻¹ = c') :
    (Finset.univ.filter (fun g : Equiv.Perm α => g * c * g⁻¹ = σ)).card ≤
    (Finset.univ.filter (fun g : Equiv.Perm α => g * c' * g⁻¹ = σ')).card := by
  subst ha hb
  refine Finset.card_le_card_of_injOn (fun g => a * g * b⁻¹) ?_ ?_
  · intro g hg
    have hg' : g * c * g⁻¹ = σ := by simpa using hg
    subst hg'
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    group
  · intro g _ g' _ h
    simpa using h

theorem avg_bound {α : Type} [Fintype α] [DecidableEq α] (E F C : Finset (Equiv.Perm α))
    (hE : ∀ σ, σ ∈ E ↔ (σ * σ = 1 ∧ ∀ x, σ x ≠ x))
    (hconj : ∀ σ ∈ E, ∀ τ ∈ E, ∃ a : Equiv.Perm α, a * σ * a⁻¹ = τ)
    (hF : F ⊆ E) (hC : C ⊆ E) (hCne : C.Nonempty)
    (hFi : ∀ σ ∈ F, ∀ τ ∈ F, ∃ x, σ x = τ x)
    (hCd : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → ∀ x, c x ≠ d x) :
    F.card * C.card ≤ E.card := by
  obtain ⟨c0, hc0⟩ := hCne
  have hc0E := hC hc0
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (Finset.univ.filter (fun g : Equiv.Perm α => g * c0 * g⁻¹ = c0)).card :=
    ⟨_, rfl⟩
  have hZpos : 0 < Z := by
    rw [hZ]
    exact Finset.card_pos.mpr ⟨1, by simp⟩
  have hfib : ∀ c ∈ E, ∀ σ ∈ E,
      (Finset.univ.filter (fun g : Equiv.Perm α => g * c * g⁻¹ = σ)).card = Z := by
    intro c hc σ hσ
    apply le_antisymm
    · obtain ⟨a, ha⟩ := hconj σ hσ c0 hc0E
      obtain ⟨b, hb⟩ := hconj c hc c0 hc0E
      rw [hZ]
      exact fib_le σ c0 c c0 a b ha hb
    · obtain ⟨a, ha⟩ := hconj c0 hc0E σ hσ
      obtain ⟨b, hb⟩ := hconj c0 hc0E c hc
      rw [hZ]
      exact fib_le c0 σ c0 c a b ha hb
  have hall : Fintype.card (Equiv.Perm α) = E.card * Z := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := fun g : Equiv.Perm α => g * c0 * g⁻¹) (s := Finset.univ) (t := E)
      (fun g _ => conj_mem E hE g c0 hc0E)]
    rw [Finset.sum_congr rfl (fun σ hσ => hfib c0 hc0E σ hσ)]
    simp
  have hA : ∀ c ∈ C,
      (Finset.univ.filter (fun g : Equiv.Perm α => g * c * g⁻¹ ∈ F)).card = F.card * Z := by
    intro c hc
    rw [Finset.card_eq_sum_card_fiberwise (f := fun g : Equiv.Perm α => g * c * g⁻¹)
      (s := Finset.univ.filter (fun g : Equiv.Perm α => g * c * g⁻¹ ∈ F)) (t := F)
      (fun g hg => (Finset.mem_filter.mp hg).2)]
    have : ∀ σ ∈ F, ((Finset.univ.filter (fun g : Equiv.Perm α => g * c * g⁻¹ ∈ F)).filter
        (fun g => g * c * g⁻¹ = σ)).card = Z := by
      intro σ hσ
      rw [← hfib c (hC hc) σ (hF hσ)]
      congr 1
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        rw [h]
        exact ⟨hσ, rfl⟩
    rw [Finset.sum_congr rfl this]
    simp
  have hdisj : ∀ c ∈ C, ∀ d ∈ C, c ≠ d →
      Disjoint (Finset.univ.filter (fun g : Equiv.Perm α => g * c * g⁻¹ ∈ F))
        (Finset.univ.filter (fun g : Equiv.Perm α => g * d * g⁻¹ ∈ F)) := by
    intro c hc d hd hcd
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg1 hg2
    obtain ⟨x, hx⟩ := hFi _ hg1 _ hg2
    apply hCd c hc d hd hcd (g⁻¹ x)
    simpa [Equiv.Perm.mul_apply] using hx
  have hbig := Finset.card_le_univ (Finset.biUnion C
    (fun c => Finset.univ.filter (fun g : Equiv.Perm α => g * c * g⁻¹ ∈ F)))
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hA, hall] at hbig
  simp only [Finset.sum_const, smul_eq_mul] at hbig
  have h2 : (F.card * C.card) * Z ≤ E.card * Z := by
    calc (F.card * C.card) * Z = C.card * (F.card * Z) := by ring
      _ ≤ E.card * Z := hbig
  exact Nat.le_of_mul_le_mul_right h2 hZpos

theorem h2_main (k : ℕ) (hk : 2 ≤ k) (F : Finset (Equiv.Perm (Fin (2 * k))))
    (hF1 : ∀ σ ∈ F, IsPerfectMatching σ)
    (hF2 : ∀ σ ∈ F, ∀ τ ∈ F, SetwiseIntersecting 1 σ τ) :
    F.card ≤ Nat.doubleFactorial (2 * 1 - 1) * Nat.doubleFactorial (2 * k - 2 * 1 - 1) := by
  obtain ⟨C, hCc, hC1, hC2⟩ := exists_factorization k (by omega)
  have hcard : Fintype.card (Fin (2 * k)) = 2 * k := Fintype.card_fin _
  have hEc := card_fpf_invol (Fin (2 * k)) k hcard
  have hE : ∀ σ : Equiv.Perm (Fin (2 * k)), σ ∈ (Finset.univ.filter
      (fun σ : Equiv.Perm (Fin (2 * k)) => σ * σ = 1 ∧ ∀ x, σ x ≠ x)) ↔
      (σ * σ = 1 ∧ ∀ x, σ x ≠ x) := by
    intro σ; simp
  have hconj : ∀ σ ∈ (Finset.univ.filter
      (fun σ : Equiv.Perm (Fin (2 * k)) => σ * σ = 1 ∧ ∀ x, σ x ≠ x)),
      ∀ τ ∈ (Finset.univ.filter
      (fun σ : Equiv.Perm (Fin (2 * k)) => σ * σ = 1 ∧ ∀ x, σ x ≠ x)),
      ∃ a : Equiv.Perm (Fin (2 * k)), a * σ * a⁻¹ = τ := by
    intro σ hσ τ hτ
    rw [hE] at hσ hτ
    have h1 := (fpf_iff_cycleType k hcard σ).1 hσ
    have h2 := (fpf_iff_cycleType k hcard τ).1 hτ
    have : IsConj σ τ := Equiv.Perm.isConj_iff_cycleType_eq.2 (h1.trans h2.symm)
    obtain ⟨u, hu⟩ := isConj_iff.1 this
    exact ⟨u, hu⟩
  have hFE : F ⊆ (Finset.univ.filter
      (fun σ : Equiv.Perm (Fin (2 * k)) => σ * σ = 1 ∧ ∀ x, σ x ≠ x)) := by
    intro σ hσ
    rw [hE]
    exact hF1 σ hσ
  have hCE : C ⊆ (Finset.univ.filter
      (fun σ : Equiv.Perm (Fin (2 * k)) => σ * σ = 1 ∧ ∀ x, σ x ≠ x)) := by
    intro σ hσ
    rw [hE]
    exact hC1 σ hσ
  have hCne : C.Nonempty := by
    rw [← Finset.card_pos, hCc]; omega
  have hFi : ∀ σ ∈ F, ∀ τ ∈ F, ∃ x, σ x = τ x := fun σ hσ τ hτ =>
    inter_one σ τ (hF1 σ hσ) (hF1 τ hτ) (hF2 σ hσ τ hτ)
  have hb := avg_bound _ F C hE hconj hFE hCE hCne hFi hC2
  rw [hCc] at hb
  have hb2 : F.card * (2 * k - 1) ≤ Nat.doubleFactorial (2 * k - 1) := by
    rw [← hEc]; convert hb
  clear hb
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have e1 : 2 * (m + 2) - 1 = (2 * m + 1) + 2 := by omega
  have e2 : 2 * (m + 2) - 2 * 1 - 1 = 2 * m + 1 := by omega
  rw [e1, Nat.doubleFactorial_add_two] at hb2
  rw [e2]
  have e4 : Nat.doubleFactorial (2 * 1 - 1) = 1 := by decide
  rw [e4, one_mul]
  exact Nat.le_of_mul_le_mul_right (by linarith) (by omega : 0 < 2 * m + 1 + 2)

end OMA.PM2110

theorem OMA.solution : OMA.R_arxiv_2110_02175_R1.H2 :=
  fun k hk F hF1 hF2 => OMA.PM2110.h2_main k hk F hF1 hF2
