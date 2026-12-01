import OMAStatements.S_arxiv_2402_15311
namespace OMA.P_arxiv_2402_15311

open Set Filter Topology

theorem main_proof : type_of% @OMA.S_arxiv_2402_15311.main := by
  intro V _ N a u v du dv ha hu hv hineq h0 t0 ht0 i0
  have hw : ∀ t, 0 ≤ t → ∀ i, HasDerivWithinAt (fun s => u s i - v s i)
      (du t i - dv t i) (Ici 0) t := fun t ht i => (hu t ht i).sub (hv t ht i)
  set S : Set ℝ := {t | ∀ i, v t i ≤ u t i} with hS
  have key : ∀ x, 0 ≤ x → x ∈ S → S ∈ 𝓝[>] x := by
    intro x hx hxS
    have hsub : Ioi x ⊆ Ici (0 : ℝ) := fun t ht => le_of_lt (lt_of_le_of_lt hx ht)
    have hall : ∀ i, ∀ᶠ t in 𝓝[>] x, v t i ≤ u t i := by
      intro i
      rcases (sub_nonneg.2 (hxS i)).lt_or_eq with hpos | hzero
      · have hc := ((hw x hx i).continuousWithinAt.mono hsub).tendsto
        filter_upwards [hc.eventually (lt_mem_nhds hpos)] with t ht
        linarith
      · have hd : 0 < du x i - dv x i := by
          have h1 := hineq x hx i
          have h2 : 0 ≤ ∑ j ∈ N i, a x i j * (u x j - u x i)
              - ∑ j ∈ N i, a x i j * (v x j - v x i) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_nonneg
            intro j hj
            have : a x i j * (u x j - u x i) - a x i j * (v x j - v x i)
                = a x i j * ((u x j - v x j) - (u x i - v x i)) := by ring
            rw [this]
            apply mul_nonneg (ha x hx i j hj)
            have := hxS j
            linarith
          linarith
        have hd' := ((hw x hx i).mono hsub)
        rw [hasDerivWithinAt_iff_tendsto_slope' (show x ∉ Ioi x from lt_irrefl x)] at hd'
        filter_upwards [hd'.eventually (lt_mem_nhds hd), self_mem_nhdsWithin] with t ht htx
        rw [slope_def_field] at ht
        have := (div_pos_iff_of_pos_right (sub_pos.2 (show x < t from htx))).1 ht
        linarith
    exact (Filter.eventually_all.2 hall)
  have hcont : ContinuousOn (fun t => fun i => u t i - v t i) (Icc 0 t0) := by
    apply continuousOn_pi.2
    intro i t ht
    exact (hw t ht.1 i).continuousWithinAt.mono Icc_subset_Ici_self
  have hT : IsClosed {g : V → ℝ | ∀ i, 0 ≤ g i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have hcl : IsClosed (S ∩ Icc 0 t0) := by
    have := hcont.preimage_isClosed_of_isClosed isClosed_Icc hT
    convert this using 1
    ext t
    simp [hS, sub_nonneg, and_comm]
  have := hcl.Icc_subset_of_forall_mem_nhdsWithin (show (0 : ℝ) ∈ S from h0)
    (fun x hx => key x hx.2.1 hx.1)
  exact this ⟨ht0, le_rfl⟩ i0

end OMA.P_arxiv_2402_15311

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15311.main :=
  OMA.P_arxiv_2402_15311.main_proof
