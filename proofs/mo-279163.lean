import OMAStatements.S_mo_279163
-- Credit: @LordMike
-- Counterexample idea adapted from Mikhail Ostrovskii's MathOverflow answer (CC BY-SA 4.0).

namespace OMA.P_mo_279163

open OMA.S_mo_279163 (gauge)

/-! Counterexample: `F = ℓ¹(ℕ × ℕ)` and `E` the functionals whose row `n` is eventually
constant with value `ℓ`, and whose entry at `(n, 0)` is `ℓ / (n + 1)`. Then the gauge is
the weighted `ℓ¹` norm with weight `1 / (n + 1)` at `(n, 0)` and `1` elsewhere. -/

open Filter Topology

abbrev Fs := lp (fun _ : ℕ × ℕ => ℝ) 1

noncomputable def dl (j : ℕ × ℕ) : Fs := lp.single 1 j 1

noncomputable def wt (j : ℕ × ℕ) : ℝ := if j.2 = 0 then 1 / ((j.1 : ℝ) + 1) else 1

lemma wt_pos (j : ℕ × ℕ) : 0 < wt j := by unfold wt; split_ifs <;> positivity

lemma wt_le_one (j : ℕ × ℕ) : wt j ≤ 1 := by
  unfold wt; split_ifs
  · rw [div_le_one (by positivity)]; linarith [(j.1.cast_nonneg : (0:ℝ) ≤ j.1)]
  · exact le_rfl

lemma norm_eq (y : Fs) : ‖y‖ = ∑' j, |y j| := by
  rw [lp.norm_eq_tsum_rpow (by simp)]; simp

lemma summ (y : Fs) : Summable fun j => |y j| := by
  have := (lp.memℓp y).summable (by simp); simpa using this

lemma coord_le (y : Fs) (s : Finset (ℕ × ℕ)) : ∑ j ∈ s, |y j| ≤ ‖y‖ := by
  rw [norm_eq]; exact (summ y).sum_le_tsum s (fun _ _ => abs_nonneg _)

lemma expand (e : Fs →L[ℝ] ℝ) (y : Fs) : HasSum (fun j => y j * e (dl j)) (e y) := by
  have := (lp.hasSum_single (by simp) y).mapL e
  convert this using 2 with j
  have h : lp.single 1 j (y j) = y j • dl j := by
    rw [dl, ← lp.single_smul]; simp
  rw [h, map_smul, smul_eq_mul]

lemma e_single (e : Fs →L[ℝ] ℝ) (j : ℕ × ℕ) : |e (dl j)| ≤ ‖e‖ := by
  have := e.le_opNorm (dl j)
  rwa [dl, lp.norm_single (by simp), norm_one, mul_one, Real.norm_eq_abs] at this

def Esub : Submodule ℝ (Fs →L[ℝ] ℝ) where
  carrier := {e | ∀ n, ∃ K, ∀ k, K < k → e (dl (n, 0)) = wt (n, 0) * e (dl (n, k))}
  zero_mem' := by intro n; exact ⟨0, fun k _ => by simp⟩
  add_mem' := by
    intro a b ha hb n
    obtain ⟨K1, h1⟩ := ha n
    obtain ⟨K2, h2⟩ := hb n
    refine ⟨max K1 K2, fun k hk => ?_⟩
    simp only [add_apply]
    rw [h1 k (lt_of_le_of_lt (le_max_left _ _) hk), h2 k (lt_of_le_of_lt (le_max_right _ _) hk)]
    ring
  smul_mem' := by
    intro c a ha n
    obtain ⟨K, h⟩ := ha n
    refine ⟨K, fun k hk => ?_⟩
    simp only [smul_apply, smul_eq_mul]
    rw [h k hk]; ring

lemma E_bound {e : Fs →L[ℝ] ℝ} (he : e ∈ Esub) (j : ℕ × ℕ) : |e (dl j)| ≤ wt j * ‖e‖ := by
  obtain ⟨n, k⟩ := j
  by_cases hk : k = 0
  · subst hk
    obtain ⟨K, h⟩ := he n
    rw [h (K + 1) (by omega), abs_mul, abs_of_pos (wt_pos _)]
    exact mul_le_mul_of_nonneg_left (e_single e _) (wt_pos _).le
  · have : wt (n, k) = 1 := by simp [wt, hk]
    rw [this, one_mul]; exact e_single e _

noncomputable def Wn (y : Fs) : ℝ := ∑' j, wt j * |y j|

lemma Wsumm (y : Fs) : Summable fun j => wt j * |y j| :=
  (summ y).of_nonneg_of_le (fun j => mul_nonneg (wt_pos j).le (abs_nonneg _))
    (fun j => mul_le_of_le_one_left (abs_nonneg _) (wt_le_one j))

lemma gauge_le (y : Fs) : gauge Esub y ≤ Wn y := by
  apply Real.sSup_le
  · rintro t ⟨e, he, hne, rfl⟩
    have hpos : 0 < ‖e‖ := norm_pos_iff.mpr hne
    rw [div_le_iff₀ hpos, Real.norm_eq_abs]
    have hs := expand e y
    have hb : ∀ j, ‖y j * e (dl j)‖ ≤ ‖e‖ * (wt j * |y j|) := by
      intro j
      rw [Real.norm_eq_abs, abs_mul]
      have := E_bound he j
      have := abs_nonneg (y j)
      nlinarith
    have hg : Summable fun j => ‖e‖ * (wt j * |y j|) := (Wsumm y).mul_left _
    calc |e y| = ‖∑' j, y j * e (dl j)‖ := by rw [hs.tsum_eq, Real.norm_eq_abs]
      _ ≤ ∑' j, ‖e‖ * (wt j * |y j|) := tsum_of_norm_bounded hg.hasSum hb
      _ = Wn y * ‖e‖ := by rw [tsum_mul_left, Wn, mul_comm]
  · exact tsum_nonneg fun j => mul_nonneg (wt_pos j).le (abs_nonneg _)

lemma gauge_nonneg (y : Fs) : 0 ≤ gauge Esub y := by
  apply Real.sSup_nonneg
  rintro t ⟨e, -, -, rfl⟩
  positivity

lemma le_gauge {e : Fs →L[ℝ] ℝ} (he : e ∈ Esub) (hne : e ≠ 0) (y : Fs) :
    |e y| / ‖e‖ ≤ gauge Esub y := by
  apply le_csSup
  · refine ⟨‖y‖, ?_⟩
    rintro t ⟨e', -, -, rfl⟩
    exact div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) (by
      rw [mul_comm]; exact e'.le_opNorm y)
  · exact ⟨e, he, hne, by rw [Real.norm_eq_abs]⟩

lemma Tsm (f : ℕ × ℕ → ℝ) (hf : ∀ j, |f j| ≤ 1) (y : Fs) : Summable fun j => f j * y j :=
  Summable.of_norm_bounded (summ y) (fun j => by
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hf j))

noncomputable def Tf (f : ℕ × ℕ → ℝ) (hf : ∀ j, |f j| ≤ 1) : Fs →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun y => ∑' j, f j * y j
      map_add' := fun y z => by
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        exact (Tsm f hf y).tsum_add (Tsm f hf z)
      map_smul' := fun c y => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← tsum_mul_left]; congr 1; ext j; ring }
    1 (fun y => by
      rw [one_mul, norm_eq]
      exact tsum_of_norm_bounded (summ y).hasSum (fun j => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hf j)))

lemma Tf_apply (f : ℕ × ℕ → ℝ) (hf : ∀ j, |f j| ≤ 1) (y : Fs) :
    Tf f hf y = ∑' j, f j * y j := rfl

lemma Tf_norm (f : ℕ × ℕ → ℝ) (hf : ∀ j, |f j| ≤ 1) : ‖Tf f hf‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma Tf_single (f : ℕ × ℕ → ℝ) (hf : ∀ j, |f j| ≤ 1) (j : ℕ × ℕ) : Tf f hf (dl j) = f j := by
  rw [Tf_apply, tsum_eq_single j]
  · simp [dl, lp.single_apply]
  · intro i hi; simp [dl, lp.single_apply, hi]

lemma le_gauge_T (f : ℕ × ℕ → ℝ) (hf : ∀ j, |f j| ≤ 1) (hE : Tf f hf ∈ Esub) (y : Fs) :
    Tf f hf y ≤ gauge Esub y := by
  by_cases h : Tf f hf y ≤ 0
  · exact h.trans (gauge_nonneg y)
  push Not at h
  have hne : Tf f hf ≠ 0 := fun h0 => by rw [h0] at h; simp at h
  have hpos : 0 < ‖Tf f hf‖ := norm_pos_iff.mpr hne
  refine le_trans ?_ (le_gauge hE hne y)
  rw [le_div_iff₀ hpos]
  calc Tf f hf y * ‖Tf f hf‖ ≤ Tf f hf y * 1 := mul_le_mul_of_nonneg_left (Tf_norm f hf) h.le
    _ ≤ |Tf f hf y| := by rw [mul_one]; exact le_abs_self _

lemma W_le (y : Fs) : Wn y ≤ gauge Esub y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := (summ y).vanishing (Iio_mem_nhds (half_pos hε))
  set N := s.sup (fun j => j.1 + j.2) + 1 with hN
  have hsN : ∀ j ∈ s, j.1 < N ∧ j.2 < N := fun j hj => by
    have := Finset.le_sup (f := fun j : ℕ × ℕ => j.1 + j.2) hj
    omega
  let sg : ℝ → ℝ := fun t => if 0 ≤ t then 1 else -1
  have sg_abs : ∀ t, |sg t| ≤ 1 := fun t => by simp only [sg]; split_ifs <;> simp
  have sg_mul : ∀ t, sg t * t = |t| := fun t => by
    simp only [sg]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.mp h)]; ring
  let f : ℕ × ℕ → ℝ := fun j => if j.1 < N then
    (if j.2 = 0 then wt j * sg (y (j.1, 0)) else if j.2 < N then sg (y j) else sg (y (j.1, 0)))
    else 0
  have hf : ∀ j, |f j| ≤ 1 := fun j => by
    simp only [f]; split_ifs
    · rw [abs_mul, abs_of_pos (wt_pos j)]
      exact mul_le_one₀ (wt_le_one j) (abs_nonneg _) (sg_abs _)
    · exact sg_abs _
    · exact sg_abs _
    · simp
  have hE : Tf f hf ∈ Esub := by
    intro n
    refine ⟨N, fun k hk => ?_⟩
    rw [Tf_single, Tf_single]
    simp only [f]
    have hk0 : k ≠ 0 := by omega
    have hkN : ¬ k < N := by omega
    split_ifs <;> first | rfl | simp_all
  have key : Wn y - Tf f hf y ≤ ε := by
    let g : ℕ × ℕ → ℝ := fun j => if ¬ (j.1 < N ∧ j.2 < N) then 2 * |y j| else 0
    have hg : Summable g := ((summ y).mul_left 2).of_nonneg_of_le
      (fun j => by simp only [g]; split_ifs <;> positivity)
      (fun j => by simp only [g]; split_ifs <;> first | positivity | exact le_rfl)
    rw [Wn, Tf_apply, ← (Wsumm y).tsum_sub (Tsm f hf y)]
    calc ∑' j, (wt j * |y j| - f j * y j) ≤ ∑' j, g j := by
          refine ((Wsumm y).sub (Tsm f hf y)).tsum_le_tsum ?_ hg
          rintro ⟨n, k⟩
          simp only [g, f]
          by_cases hb : n < N ∧ k < N
          · rw [if_neg (not_not.mpr hb), if_pos hb.1]
            by_cases hk : k = 0
            · subst hk; simp only [if_true]
              rw [mul_assoc, sg_mul]; simp
            · rw [if_neg hk, if_pos hb.2, sg_mul]; simp [wt, hk]
          · rw [if_pos hb]
            have h1 : wt (n, k) * |y (n, k)| ≤ |y (n, k)| :=
              mul_le_of_le_one_left (abs_nonneg _) (wt_le_one _)
            have h2 : -(f (n, k) * y (n, k)) ≤ |y (n, k)| := by
              refine (neg_le_abs _).trans ?_
              rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hf _)
            simp only [f] at h2
            linarith
      _ ≤ ε := by
          refine tsum_le_of_sum_le' hε.le fun t => ?_
          simp only [g]
          rw [← Finset.sum_filter, ← Finset.mul_sum]
          have hd : Disjoint (t.filter fun j => ¬ (j.1 < N ∧ j.2 < N)) s := by
            rw [Finset.disjoint_left]
            intro j hj hjs
            exact (Finset.mem_filter.mp hj).2 (hsN j hjs)
          have := hs _ hd
          simp only [Set.mem_Iio] at this
          linarith
  linarith [le_gauge_T f hf hE y]

lemma gauge_eq (y : Fs) : Wn y = gauge Esub y := le_antisymm (W_le y) (gauge_le y)

lemma total (x : Fs) (hx : ∀ e : Fs →L[ℝ] ℝ, e ∈ Esub → e x = 0) : x = 0 := by
  have h0 : gauge Esub x ≤ 0 :=
    Real.sSup_le (by rintro t ⟨e, he, -, rfl⟩; simp [hx e he]) le_rfl
  have hW : Wn x ≤ 0 := (W_le x).trans h0
  apply lp.ext
  funext j
  have h1 : wt j * |x j| ≤ Wn x :=
    (Wsumm x).le_tsum j (fun k _ => mul_nonneg (wt_pos k).le (abs_nonneg _))
  have h2 := wt_pos j
  have h3 : |x j| ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_pos h2 hc
    linarith
  simpa using abs_nonpos_iff.mp h3

lemma complete (u : ℕ → Fs) (hu : ∀ n, ‖u n‖ ≤ 1)
    (hC : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j → gauge Esub (u i - u j) < ε) :
    ∃ x : Fs, ‖x‖ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i : ℕ, N ≤ i → gauge Esub (u i - x) < ε := by
  simp only [← gauge_eq] at hC ⊢
  have hcoord : ∀ j, CauchySeq (fun i => u i j) := by
    intro j
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hC (ε * wt j) (mul_pos hε (wt_pos j))
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := hN m n hm hn
    have h2 : wt j * |(u m - u n) j| ≤ Wn (u m - u n) :=
      (Wsumm _).le_tsum j (fun k _ => mul_nonneg (wt_pos k).le (abs_nonneg _))
    rw [lp.coeFn_sub, Pi.sub_apply] at h2
    rw [Real.dist_eq]
    have h3 : |u m j - u n j| * wt j < ε * wt j := by linarith
    exact lt_of_mul_lt_mul_right h3 (wt_pos j).le
  choose x0 hx0 using fun j => cauchySeq_tendsto_of_complete (hcoord j)
  have hsum : ∀ s : Finset (ℕ × ℕ), ∑ j ∈ s, |x0 j| ≤ 1 := by
    intro s
    have ht : Tendsto (fun i => ∑ j ∈ s, |u i j|) atTop (𝓝 (∑ j ∈ s, |x0 j|)) :=
      tendsto_finsetSum _ (fun j _ => (hx0 j).abs)
    exact le_of_tendsto' ht (fun i => (coord_le (u i) s).trans (hu i))
  have hmem : Memℓp x0 1 := memℓp_gen' (C := 1) (by intro s; simpa using hsum s)
  refine ⟨⟨x0, hmem⟩, ?_, ?_⟩
  · apply lp.norm_le_of_forall_sum_le (by simp) zero_le_one
    intro s; simpa using hsum s
  · intro ε hε
    obtain ⟨N, hN⟩ := hC (ε / 2) (half_pos hε)
    refine ⟨N, fun i hi => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
    apply tsum_le_of_sum_le' (half_pos hε).le
    intro s
    have ht : Tendsto (fun k => ∑ j ∈ s, wt j * |u i j - u k j|) atTop
        (𝓝 (∑ j ∈ s, wt j * |((u i - ⟨x0, hmem⟩ : Fs) : ℕ × ℕ → ℝ) j|)) := by
      rw [lp.coeFn_sub]
      exact tendsto_finsetSum _ fun j _ => ((tendsto_const_nhds.sub (hx0 j)).abs).const_mul _
    refine le_of_tendsto ht (eventually_atTop.2 ⟨N, fun k hk => ?_⟩)
    have h1 : ∑ j ∈ s, wt j * |(u i - u k) j| ≤ Wn (u i - u k) :=
      (Wsumm _).sum_le_tsum s (fun k _ => mul_nonneg (wt_pos k).le (abs_nonneg _))
    rw [lp.coeFn_sub] at h1
    exact h1.trans (hN i k hi hk).le

end OMA.P_mo_279163

open OMA.P_mo_279163 OMA.S_mo_279163 in
theorem OMA.solution : type_of% @OMA.S_mo_279163.main := by
  intro h
  obtain ⟨r, hr, hn⟩ := h ℝ Fs Esub total complete
  obtain ⟨n, hn'⟩ := exists_nat_one_div_lt hr
  have h1 := hn (dl (n, 0))
  rw [dl, lp.norm_single (by simp), norm_one, mul_one] at h1
  have h2 : gauge Esub (dl (n, 0)) ≤ wt (n, 0) :=
    Real.sSup_le (by
      rintro t ⟨e, he, hne, rfl⟩
      rw [div_le_iff₀ (norm_pos_iff.mpr hne), Real.norm_eq_abs]
      exact E_bound he _) (wt_pos _).le
  have h3 : wt (n, 0) = 1 / ((n : ℝ) + 1) := by simp [wt]
  rw [dl] at h2
  linarith
