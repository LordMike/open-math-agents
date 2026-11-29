import OMAReductions.R_mse_217774_R1
import Mathlib
-- Credit: @LordMike

/-! Finite cyclic groups: the presentation `⟨x | x^n⟩` realises both minima. -/

namespace OMA.R_mse_217774_R1.Step

/-- A finite cyclic group has the presentation `⟨x | x^n⟩`, `n = |G|`. -/
lemma hasPres_one_one (G : Type) [Group G] [Finite G] (hc : IsCyclic G) :
    OMA.S_mse_217774.HasPres G 1 1 := by
  obtain ⟨g, hg⟩ := hc.exists_generator
  set n := Nat.card G
  refine ⟨fun _ => FreeGroup.of 0 ^ n, ?_⟩
  set rels : Set (FreeGroup (Fin 1)) := Set.range (fun _ : Fin 1 => FreeGroup.of 0 ^ n)
  have hrel : ∀ r ∈ rels, FreeGroup.lift (fun _ : Fin 1 => g) r = 1 := by
    rintro r ⟨i, rfl⟩
    simp [n, pow_card_eq_one']
  let φ : PresentedGroup rels →* G := PresentedGroup.toGroup hrel
  have hφ : φ (PresentedGroup.of 0) = g := PresentedGroup.toGroup.of hrel
  have hord : orderOf g = n := orderOf_eq_card_of_forall_mem_zpowers hg
  -- every element of the presented group is a power of the generator
  have hgen : ∀ z : PresentedGroup rels, ∃ k : ℤ, (PresentedGroup.of 0) ^ k = z := by
    intro z
    have hz : z ∈ (⊤ : Subgroup (PresentedGroup rels)) := Subgroup.mem_top z
    rw [← PresentedGroup.closure_range_of] at hz
    have hr : Set.range (PresentedGroup.of (rels := rels)) = {PresentedGroup.of 0} := by
      ext y
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        rw [Subsingleton.elim i 0]
      · rintro rfl
        exact ⟨0, rfl⟩
    rw [hr, ← Subgroup.zpowers_eq_closure] at hz
    exact Subgroup.mem_zpowers_iff.1 hz
  have hxn : (PresentedGroup.of 0 : PresentedGroup rels) ^ n = 1 := by
    have : (PresentedGroup.of 0 : PresentedGroup rels) ^ n = PresentedGroup.mk rels
        (FreeGroup.of 0 ^ n) := by
      rw [map_pow]
      rfl
    rw [this]
    exact PresentedGroup.one_of_mem ⟨0, rfl⟩
  refine ⟨MulEquiv.ofBijective φ ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_one]
    intro z hz
    obtain ⟨k, rfl⟩ := hgen z
    rw [map_zpow, hφ, ← orderOf_dvd_iff_zpow_eq_one, hord] at hz
    obtain ⟨m, rfl⟩ := hz
    rw [zpow_mul, zpow_natCast, hxn, one_zpow]
  · intro y
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg y)
    exact ⟨PresentedGroup.of 0 ^ k, by rw [map_zpow, hφ]⟩

/-- No finite nontrivial group has a presentation without relators. -/
lemma not_hasPres_zero (G : Type) [Group G] [Finite G] [Nontrivial G] (k : ℕ) :
    ¬ OMA.S_mse_217774.HasPres G k 0 := by
  rintro ⟨rel, ⟨e⟩⟩
  have hrel : Set.range rel = ∅ := Set.range_eq_empty rel
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- no generators: the presented group is trivial
    have htop := PresentedGroup.closure_range_of (Set.range rel)
    have hr : Set.range (PresentedGroup.of (rels := Set.range rel)) = ∅ :=
      Set.range_eq_empty _
    rw [hr, Subgroup.closure_empty] at htop
    obtain ⟨a, b, hab⟩ := exists_pair_ne G
    apply hab
    apply e.symm.injective
    have ha : e.symm a ∈ (⊥ : Subgroup _) := htop ▸ Subgroup.mem_top _
    have hb : e.symm b ∈ (⊥ : Subgroup _) := htop ▸ Subgroup.mem_top _
    rw [Subgroup.mem_bot] at ha hb
    rw [ha, hb]
  · -- at least one generator: the presented group maps onto the integers
    have hrels : ∀ r ∈ Set.range rel,
        FreeGroup.lift (fun _ : Fin k => Multiplicative.ofAdd (1 : ℤ)) r = 1 := by
      intro r hr
      rw [hrel] at hr
      exact absurd hr (Set.notMem_empty r)
    let ψ : PresentedGroup (Set.range rel) →* Multiplicative ℤ := PresentedGroup.toGroup hrels
    have hsurj : Function.Surjective (ψ.comp e.symm.toMonoidHom) := by
      intro y
      refine ⟨e (PresentedGroup.of ⟨0, hk⟩ ^ (Multiplicative.toAdd y)), ?_⟩
      simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
        MulEquiv.symm_apply_apply, map_zpow]
      rw [show ψ (PresentedGroup.of ⟨0, hk⟩) = Multiplicative.ofAdd (1 : ℤ) from
        PresentedGroup.toGroup.of hrels]
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
      rfl
    have : Finite (Multiplicative ℤ) := Finite.of_surjective _ hsurj
    exact (inferInstance : Infinite ℤ).not_finite (this : Finite ℤ)

end OMA.R_mse_217774_R1.Step

open OMA.R_mse_217774_R1.Step in
theorem OMA.solution : OMA.R_mse_217774_R1.H1 := by
  intro G _ _ hc
  rcases subsingleton_or_nontrivial G with hG | hG
  · -- the trivial group: the empty presentation
    have hd : sInf {g | ∃ x : Fin g → G, Subgroup.closure (Set.range x) = ⊤} = 0 := by
      apply Nat.sInf_eq_zero.2
      left
      exact ⟨Fin.elim0, Subsingleton.elim _ _⟩
    have h00 : OMA.S_mse_217774.HasPres G 0 0 := by
      refine ⟨Fin.elim0, ?_⟩
      have htop := PresentedGroup.closure_range_of (Set.range (Fin.elim0 : Fin 0 → FreeGroup (Fin 0)))
      have hr : Set.range (PresentedGroup.of
          (rels := Set.range (Fin.elim0 : Fin 0 → FreeGroup (Fin 0)))) = ∅ :=
        Set.range_eq_empty _
      rw [hr, Subgroup.closure_empty] at htop
      have hP : ∀ z : PresentedGroup (Set.range (Fin.elim0 : Fin 0 → FreeGroup (Fin 0))), z = 1 :=
        fun z => Subgroup.mem_bot.1 (htop ▸ Subgroup.mem_top z)
      refine ⟨MulEquiv.ofBijective (1 : _ →* G) ⟨fun a b _ => by rw [hP a, hP b], fun y =>
        ⟨1, Subsingleton.elim _ _⟩⟩⟩
    have hr : sInf {r | ∃ g, OMA.S_mse_217774.HasPres G g r} = 0 := by
      apply Nat.sInf_eq_zero.2
      left
      exact ⟨0, h00⟩
    rw [hd, hr]
    exact h00
  · have hd : sInf {g | ∃ x : Fin g → G, Subgroup.closure (Set.range x) = ⊤} = 1 := by
      obtain ⟨g, hg⟩ := hc.exists_generator
      apply IsLeast.csInf_eq
      refine ⟨⟨fun _ => g, ?_⟩, ?_⟩
      · rw [Set.range_const, ← Subgroup.zpowers_eq_closure]
        exact eq_top_iff.2 fun y _ => hg y
      · intro k ⟨x, hx⟩
        by_contra hk
        have hk0 : k = 0 := by omega
        subst hk0
        rw [Set.range_eq_empty, Subgroup.closure_empty] at hx
        obtain ⟨a, b, hab⟩ := exists_pair_ne G
        apply hab
        have ha : a ∈ (⊥ : Subgroup G) := hx ▸ Subgroup.mem_top a
        have hb : b ∈ (⊥ : Subgroup G) := hx ▸ Subgroup.mem_top b
        rw [Subgroup.mem_bot] at ha hb
        rw [ha, hb]
    have hr : sInf {r | ∃ g, OMA.S_mse_217774.HasPres G g r} = 1 := by
      apply IsLeast.csInf_eq
      refine ⟨⟨1, hasPres_one_one G hc⟩, ?_⟩
      intro r ⟨k, hk⟩
      by_contra hr
      have hr0 : r = 0 := by omega
      subst hr0
      exact not_hasPres_zero G k hk
    rw [hd, hr]
    exact hasPres_one_one G hc
