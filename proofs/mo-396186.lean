import OMAStatements.S_mo_396186
import Mathlib

-- Credit: @LordMike

open OMA.S_mo_396186 Filter
open scoped Topology

private noncomputable def E396 (z : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * z)

private noncomputable def F396 (z : ℂ) : ℂ := 2 * Real.pi * Complex.I / (E396 z - 1) + 1 / (z + 1)

private lemma two_pi_I_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

private lemma E_eq_one {z : ℂ} (h : E396 z = 1) : ∃ n : ℤ, z = n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨n, mul_left_cancel₀ two_pi_I_ne ?_⟩
  linear_combination hn

private lemma E_int (n : ℤ) : E396 ((n : ℝ) : ℂ) = 1 := by
  unfold E396
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) : ℂ) = n * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

private lemma upper_ne {z : ℂ} (hz : z ∈ upper) (x : ℝ) : z ≠ (x : ℂ) := by
  intro h; rw [h] at hz; simp [upper] at hz

private lemma E_ne_one {z : ℂ} (hz : z ∈ upper) : E396 z ≠ 1 := by
  intro h; obtain ⟨n, rfl⟩ := E_eq_one h; simp [upper] at hz

private lemma add_one_ne {z : ℂ} (hz : z ∈ upper) : z + 1 ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp [upper] at hz this
  linarith

private lemma neBot (x : ℝ) : (𝓝[upper] (x : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  refine ⟨x + ((ε / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
  · simp [upper]; linarith
  · rw [Complex.dist_eq]
    simp
    rw [abs_of_pos hε]
    linarith

private lemma order_lt {f : ℂ → ℂ} {x s t : ℝ} (hs : hasOrder f x s) (ht : hasOrder f x t) :
    ¬ s < t := by
  intro hst
  have := neBot x
  obtain ⟨b, hb, hbs⟩ := hs
  obtain ⟨c, hc, hct⟩ := ht
  have h1 := (hbs.div hct hc).norm
  have hev : ∀ᶠ z in 𝓝[upper] (x : ℂ), f z / (z - x) ^ (s : ℂ) ≠ 0 := hbs.eventually_ne hb
  have hp : 0 < t - s := sub_pos.2 hst
  have h2 : Tendsto (fun z : ℂ => ‖z - x‖ ^ (t - s)) (𝓝[upper] (x : ℂ)) (𝓝 0) := by
    have h0 : Tendsto (fun z : ℂ => ‖z - x‖) (𝓝[upper] (x : ℂ)) (𝓝 0) := by
      have := ((by fun_prop : Continuous fun z : ℂ => ‖z - x‖).tendsto (x : ℂ)).mono_left
        (nhdsWithin_le_nhds (s := upper))
      simpa using this
    have hc' := ((Real.continuous_rpow_const hp.le).tendsto 0).comp h0
    simpa [Function.comp_def, Real.zero_rpow hp.ne'] using hc'
  have h3 : Tendsto (fun z : ℂ => ‖(f z / (z - x) ^ (s : ℂ)) / (f z / (z - x) ^ (t : ℂ))‖)
      (𝓝[upper] (x : ℂ)) (𝓝 0) := by
    refine h2.congr' ?_
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hzu
    have hw : z - x ≠ 0 := sub_ne_zero.2 (upper_ne hzu x)
    have hfz : f z ≠ 0 := by intro h; apply hz; simp [h]
    have hws : (z - x) ^ (s : ℂ) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; tauto
    have hwt : (z - x) ^ (t : ℂ) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; tauto
    rw [show (f z / (z - x) ^ (s : ℂ)) / (f z / (z - x) ^ (t : ℂ))
        = (z - x) ^ (t : ℂ) / (z - x) ^ (s : ℂ) by field_simp]
    rw [norm_div, Complex.norm_cpow_real, Complex.norm_cpow_real,
      Real.rpow_sub (norm_pos_iff.2 hw)]
  have := tendsto_nhds_unique h1 h3
  simp [hb, hc] at this

private lemma slope_lim {x : ℝ} (hx : E396 x = 1) :
    Tendsto (fun z : ℂ => 2 * Real.pi * Complex.I * (z - x) / (E396 z - 1))
      (𝓝[upper] (x : ℂ)) (𝓝 1) := by
  have hd : HasDerivAt E396 (2 * Real.pi * Complex.I) (x : ℂ) := by
    have := ((hasDerivAt_id (x : ℂ)).const_mul (2 * Real.pi * Complex.I)).cexp
    simp only [E396] at hx
    simp only [id, hx, mul_one, one_mul] at this
    exact this
  have hs := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono _ (fun z hz => upper_ne hz x))
  have hs' := (hs.inv₀ two_pi_I_ne).const_mul (2 * Real.pi * Complex.I)
  rw [mul_inv_cancel₀ two_pi_I_ne] at hs'
  refine hs'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [slope_def_field, hx]
  have hw : z - x ≠ 0 := sub_ne_zero.2 (upper_ne hz x)
  have he : E396 z - 1 ≠ 0 := sub_ne_zero.2 (E_ne_one hz)
  field_simp

private lemma lim_int {x : ℝ} (hx : E396 x = 1) :
    Tendsto (fun z : ℂ => (z - x) * F396 z)
      (𝓝[upper] (x : ℂ)) (𝓝 (1 + if x = -1 then 1 else 0)) := by
  have h2 : Tendsto (fun z : ℂ => (z - x) / (z + 1)) (𝓝[upper] (x : ℂ))
      (𝓝 (if x = -1 then 1 else 0)) := by
    split_ifs with h
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have := add_one_ne hz
      rw [h]; push_cast
      rw [sub_neg_eq_add, div_self this]
    · have hx1 : (x : ℂ) + 1 ≠ 0 := by
        intro h'; apply h; exact_mod_cast eq_neg_of_add_eq_zero_left h'
      have := ((tendsto_id (x := 𝓝 (x : ℂ))).sub_const (x : ℂ)).div
        ((tendsto_id (x := 𝓝 (x : ℂ))).add_const (1 : ℂ)) hx1
      have := this.mono_left (nhdsWithin_le_nhds (s := upper))
      simp only [id, sub_self, zero_div] at this
      exact this
  refine ((slope_lim hx).add h2).congr' ?_
  filter_upwards with z
  simp only [F396]
  ring

private lemma F_ne {x : ℝ} (hx : E396 x ≠ 1) : F396 x ≠ 0 := by
  intro h
  have hx1 : (x : ℂ) + 1 ≠ 0 := by
    intro h'
    apply hx
    rw [show (x : ℂ) = ((-1 : ℤ) : ℝ) by push_cast; linear_combination h']
    exact E_int (-1)
  have he : E396 x - 1 ≠ 0 := sub_ne_zero.2 hx
  simp only [F396] at h
  field_simp at h
  have hre := congrArg Complex.re h
  simp [E396, Complex.exp_re] at hre
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 (by linarith)
  apply hx
  rw [show x = (n : ℝ) by nlinarith [Real.pi_pos]]
  exact E_int n

private lemma growth : Tendsto (fun z : ℂ => F396 z / z ^ (((1 : ℝ)) : ℂ))
    (comap (fun z : ℂ => ‖z‖) atTop ⊓ principal {z : ℂ | 1 ≤ z.im}) (𝓝 0) := by
  have hb : ∀ z : ℂ, 1 ≤ z.im → ‖F396 z‖ ≤ 4 * Real.pi + 1 := by
    intro z hz
    have hE : ‖E396 z‖ ≤ 1 / 2 := by
      simp only [E396, Complex.norm_exp]
      have : (2 * Real.pi * Complex.I * z).re = -(2 * Real.pi * z.im) := by simp
      rw [this, Real.exp_neg]
      have h1 := Real.add_one_le_exp (2 * Real.pi * z.im)
      have h2 : 2 ≤ 2 * Real.pi * z.im + 1 := by nlinarith [Real.pi_gt_three]
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hE1 : 1 / 2 ≤ ‖E396 z - 1‖ := by
      have := norm_sub_norm_le (1 : ℂ) (E396 z)
      rw [norm_sub_rev] at this
      simp at this
      linarith
    have hz1 : 1 ≤ ‖z + 1‖ := by
      have := Complex.abs_im_le_norm (z + 1)
      simp at this
      rw [abs_of_pos (by linarith)] at this
      linarith
    calc ‖F396 z‖ ≤ ‖2 * Real.pi * Complex.I / (E396 z - 1)‖ + ‖1 / (z + 1)‖ := norm_add_le _ _
      _ ≤ 4 * Real.pi + 1 := by
        gcongr
        · rw [norm_div]
          have : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
            simp [Real.pi_pos.le]
          rw [this, div_le_iff₀ (by linarith)]
          nlinarith [Real.pi_pos]
        · rw [norm_div, norm_one, div_le_one (by linarith)]
          exact hz1
  have hn : Tendsto (fun z : ℂ => ‖z‖)
      (comap (fun z : ℂ => ‖z‖) atTop ⊓ principal {z : ℂ | 1 ≤ z.im}) atTop :=
    tendsto_comap.mono_left inf_le_left
  apply squeeze_zero_norm' (a := fun z => (4 * Real.pi + 1) / ‖z‖)
  · filter_upwards [mem_inf_of_right (mem_principal_self _), hn.eventually_gt_atTop 0]
      with z hz hz0
    simp only [Complex.ofReal_one, Complex.cpow_one, norm_div]
    exact div_le_div_of_nonneg_right (hb z hz) hz0.le
  · exact tendsto_const_nhds.div_atTop hn

private lemma diff : DifferentiableOn ℂ F396 upper := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  have h1 := sub_ne_zero.2 (E_ne_one hz)
  have h2 := add_one_ne hz
  unfold F396 E396 at *
  fun_prop (disch := assumption)

private lemma cont {x : ℝ} (hx : E396 x ≠ 1) (hx1 : (x : ℂ) + 1 ≠ 0) :
    ContinuousAt F396 x := by
  have h1 := sub_ne_zero.2 hx
  unfold F396 E396 at *
  fun_prop (disch := assumption)

private lemma orders (x : ℝ) : ∃ m : ℤ, hasOrder F396 x (m : ℝ) ∧
    ∀ t : ℝ, hasOrder F396 x t → t = (m : ℝ) := by
  have key : ∃ m : ℤ, hasOrder F396 x (m : ℝ) := by
    by_cases hx : E396 x = 1
    · refine ⟨-1, 1 + if x = -1 then 1 else 0, ?_, ?_⟩
      · split_ifs <;> norm_num
      · refine (lim_int hx).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        push_cast
        rw [Complex.cpow_neg_one, div_inv_eq_mul, mul_comm]
    · refine ⟨0, F396 x, F_ne hx, ?_⟩
      have hx1 : (x : ℂ) + 1 ≠ 0 := by
        intro h'
        apply hx
        rw [show (x : ℂ) = ((-1 : ℤ) : ℝ) by push_cast; linear_combination h']
        exact E_int (-1)
      have := (cont hx hx1).tendsto.mono_left (nhdsWithin_le_nhds (s := upper))
      simpa using this
  obtain ⟨m, hm⟩ := key
  exact ⟨m, hm, fun t ht => le_antisymm (not_lt.1 (order_lt hm ht)) (not_lt.1 (order_lt ht hm))⟩

theorem OMA.solution : type_of% @OMA.S_mo_396186.main := by
  intro h
  have key := h F396 diff orders ⟨1, one_pos, growth⟩ 0 1 (fun n => ?_) (-1) (by norm_num)
  · obtain ⟨b, -, hb1, hb⟩ := key
    have h2 := lim_int (E_int (-1))
    simp only [zero_add, Finset.sum_range_one, hb1, Nat.sub_self, pow_zero, div_one] at hb
    have h3 := hb.add_const 1
    simp only [sub_add_cancel, zero_add] at h3
    have := neBot ((-1 : ℤ) : ℝ)
    have := tendsto_nhds_unique h3 h2
    norm_num at this
  · refine ⟨fun _ => 1, one_ne_zero, rfl, ?_⟩
    have h2 := lim_int (x := ((n : ℤ) : ℝ)) (E_int n)
    simp only [zero_add, Finset.sum_range_one, Nat.sub_self, pow_zero, div_one]
    have h3 := h2.sub_const 1
    have hn : ((n : ℤ) : ℝ) ≠ -1 := by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      push_cast; linarith
    simp only [hn, if_false, add_zero, sub_self] at h3
    simpa using h3
