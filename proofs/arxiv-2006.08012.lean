import OMAStatements.S_arxiv_2006_08012

open OMA.S_arxiv_2006_08012

namespace OMA.Sol_arxiv_2006_08012

lemma marginal_add {n k : ℕ} (P Q : (Fin k → Fin n) → ℝ) (i : Fin k) (l : Fin n) :
    marginal (P + Q) i l = marginal P i l + marginal Q i l := by
  simp [marginal, Finset.sum_add_distrib]

lemma marginal_smul {n k : ℕ} (c : ℝ) (P : (Fin k → Fin n) → ℝ) (i : Fin k) (l : Fin n) :
    marginal (c • P) i l = c * marginal P i l := by
  simp [marginal, Finset.mul_sum]

lemma marginal_zero_of {m k : ℕ} (y : (Fin k → Fin (m + 1)) → ℝ)
    (h1 : ∀ i (l : Fin m), marginal y i l.castSucc = 0) (h2 : ∑ j, y j = 0) :
    ∀ i l, marginal y i l = 0 := by
  intro i l
  induction l using Fin.lastCases with
  | cast l => exact h1 i l
  | last =>
    have hs : ∑ l, marginal y i l = ∑ j, y j := by
      unfold marginal
      exact Finset.sum_fiberwise _ _ _
    rw [Fin.sum_univ_castSucc, h2] at hs
    simp only [h1, Finset.sum_const_zero, zero_add] at hs
    exact hs

/-- Extension by zero from the subtype of a finset. -/
noncomputable def extZ {ι : Type*} [DecidableEq ι] (S : Finset ι) : (S → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x j := if h : j ∈ S then x ⟨j, h⟩ else 0
  map_add' x y := by ext j; by_cases h : j ∈ S <;> simp [h]
  map_smul' c x := by ext j; by_cases h : j ∈ S <;> simp [h]

/-- The reduced marginal map. -/
noncomputable def redM (m k : ℕ) :
    ((Fin k → Fin (m + 1)) → ℝ) →ₗ[ℝ] ((Fin k → Fin m → ℝ) × ℝ) where
  toFun y := (fun i l => marginal y i l.castSucc, ∑ j, y j)
  map_add' x y := by
    ext <;> simp [marginal_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext <;> simp [marginal_smul, Finset.mul_sum]

end OMA.Sol_arxiv_2006_08012

open OMA.Sol_arxiv_2006_08012 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_08012.main := by
  intro n k μ P hP
  obtain ⟨hPs, hext⟩ := mem_extremePoints.1 hP
  cases n with
  | zero =>
    calc _ ≤ (Finset.univ : Finset (Fin k → Fin 0)).card := Finset.card_le_univ _
      _ = 0 ^ k := by simp
      _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      _ ≤ _ := by omega
  | succ m =>
  set S := Finset.univ.filter (fun j : Fin k → Fin (m + 1) => P j ≠ 0) with hS
  have hbd : (m + 1) * k - k + 1 = k * m + 1 := by
    rw [Nat.succ_mul, Nat.mul_comm]; omega
  rw [hbd]
  by_contra hlt
  push Not at hlt
  have hfr : Module.finrank ℝ ((Fin k → Fin m → ℝ) × ℝ) < Module.finrank ℝ (S → ℝ) := by
    simpa [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi, Module.finrank_fintype_fun_eq_card] using hlt
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := (redM m k).comp (extZ S)) hfr
  obtain ⟨x, hxk, hx0⟩ := (Submodule.ne_bot_iff _).1 hker
  set y := extZ S x with hy
  have hyM : redM m k y = 0 := hxk
  have hmar : ∀ i l, marginal y i l = 0 := by
    apply marginal_zero_of
    · intro i l
      have := congrArg (fun p => p.1 i l) hyM
      simpa [redM] using this
    · have := congrArg Prod.snd hyM
      simpa [redM] using this
  have hysupp : ∀ j, y j ≠ 0 → 0 < P j := by
    intro j hj
    have hjS : j ∈ S := by
      by_contra h
      apply hj
      simp [hy, extZ, h]
    have : P j ≠ 0 := (Finset.mem_filter.1 hjS).2
    exact lt_of_le_of_ne (hPs.1 j) (Ne.symm this)
  have hy0 : y ≠ 0 := by
    intro h
    apply hx0
    ext ⟨j, hj⟩
    have := congrFun h j
    simpa [hy, extZ, hj] using this
  -- choose a small t > 0
  have hev : ∀ j, ∀ᶠ t in nhds (0 : ℝ), 0 ≤ P j + t * y j ∧ 0 ≤ P j - t * y j := by
    intro j
    by_cases hj : y j = 0
    · simp [hj, hPs.1 j]
    · have hp := hysupp j hj
      have c1 : Filter.Tendsto (fun t : ℝ => P j + t * y j) (nhds 0) (nhds (P j)) := by
        have : Continuous (fun t : ℝ => P j + t * y j) := by fun_prop
        simpa using this.tendsto 0
      have c2 : Filter.Tendsto (fun t : ℝ => P j - t * y j) (nhds 0) (nhds (P j)) := by
        have : Continuous (fun t : ℝ => P j - t * y j) := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [c1.eventually_const_lt hp, c2.eventually_const_lt hp] with t h1 h2
      exact ⟨h1.le, h2.le⟩
  have hall : ∀ᶠ t in nhds (0 : ℝ), ∀ j, 0 ≤ P j + t * y j ∧ 0 ≤ P j - t * y j :=
    Filter.eventually_all.2 hev
  obtain ⟨t, ht, htpos⟩ := (hall.filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin).exists
    (f := nhdsWithin (0 : ℝ) (Set.Ioi 0))
  have htpos' : (0 : ℝ) < t := htpos
  have h1 : P + t • y ∈ transportPolytope μ := by
    refine ⟨fun j => by simpa using (ht j).1, fun i l => ?_⟩
    rw [marginal_add, marginal_smul, hmar, hPs.2]; ring
  have h2 : P - t • y ∈ transportPolytope μ := by
    refine ⟨fun j => by simpa using (ht j).2, fun i l => ?_⟩
    rw [sub_eq_add_neg, ← neg_smul, marginal_add, marginal_smul, hmar, hPs.2]; ring
  have hseg : P ∈ openSegment ℝ (P + t • y) (P - t • y) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext j; simp; ring
  have := (hext _ h1 _ h2 hseg).1
  apply hy0
  have h' : t • y = 0 := by
    have := congrArg (fun z => z - P) this
    simpa using this
  exact (smul_eq_zero.1 h').resolve_left htpos'.ne'
