import OMAReductions.R_arxiv_2611_22414_R1
import Mathlib
-- Credit: @LordMike

/-!
Karamata's proof of the Karamata–Feller Tauberian theorem at the origin
(Feller, Vol. II, XIII.5, Theorem 3), for the normalizer `t ^ α / (log t) ^ q`.

1. `dilate`: the normalizer is regularly varying, so the Laplace hypothesis at `t`
   gives the limit at `s * t`.
2. `poly_tendsto`: by linearity the limit holds for test functions `y * p y` of
   `y = exp (-t * X)`, with `p` a polynomial. The limit is a Gamma integral.
3. `upper`, `lower`: Weierstrass approximation gives such test functions above
   and below the indicator of `exp (-1) ≤ y`, with Gamma integrals close to `1`.
4. `main_t`: squeeze the distribution function between the two limits.
-/

namespace OMA.P_arxiv_2611_22414_R1_H3

open Filter MeasureTheory Set
open scoped Topology Polynomial

theorem dilate (φ : ℝ → ℝ) (α : ℝ) (q : ℕ) (c s : ℝ) (hs : 0 < s)
    (h : Tendsto (fun t : ℝ => t ^ α / (Real.log t) ^ q * φ t) atTop (𝓝 c)) :
    Tendsto (fun t : ℝ => t ^ α / (Real.log t) ^ q * φ (s * t)) atTop
      (𝓝 (s ^ (-α) * c)) := by
  have h1 : Tendsto (fun t : ℝ => (s * t) ^ α / (Real.log (s * t)) ^ q * φ (s * t)) atTop
      (𝓝 c) := h.comp (tendsto_id.const_mul_atTop hs)
  have h2 : Tendsto (fun t : ℝ => Real.log s / Real.log t + 1) atTop (𝓝 (0 + 1)) :=
    (Real.tendsto_log_atTop.const_div_atTop (Real.log s)).add tendsto_const_nhds
  have h3 := ((h2.pow q).const_mul (s ^ (-α))).mul h1
  simp only [zero_add, one_pow, mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 1, eventually_gt_atTop (1 / s)] with t ht hts
  have ht0 : 0 < t := by linarith
  have hst : 1 < s * t := by
    have := mul_lt_mul_of_pos_left hts hs
    rwa [mul_one_div_cancel hs.ne'] at this
  have hl : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hl' : Real.log (s * t) ≠ 0 := (Real.log_pos hst).ne'
  have e1 : Real.log s / Real.log t + 1 = Real.log (s * t) / Real.log t := by
    rw [Real.log_mul hs.ne' ht0.ne']
    field_simp
  have e2 : s ^ (-α) * (s * t) ^ α = t ^ α := by
    rw [Real.mul_rpow hs.le ht0.le, Real.rpow_neg hs.le, ← mul_assoc,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hs α).ne', one_mul]
  rw [e1, div_pow, ← e2]
  field_simp

/-- The Gamma-side integral of the comparison function `1_{x ≤ b} + s * exp (-x)`. -/
theorem integral_cmp (α : ℝ) (hα : 0 < α) (b s : ℝ) (hb : 0 ≤ b) :
    IntegrableOn (fun x : ℝ =>
        ((Iic b).indicator (fun _ => (1 : ℝ)) x + s * Real.exp (-x)) * x ^ (α - 1)) (Ioi 0) ∧
      α * ∫ x in Ioi 0,
        ((Iic b).indicator (fun _ => (1 : ℝ)) x + s * Real.exp (-x)) * x ^ (α - 1) =
        b ^ α + s * Real.Gamma (α + 1) := by
  have hG := Real.GammaIntegral_convergent hα
  have hI : IntegrableOn (fun x : ℝ => x ^ (α - 1)) (Ioc 0 b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have h1 : IntegrableOn (fun x : ℝ => (Iic b).indicator (fun x => x ^ (α - 1)) x) (Ioi 0) := by
    have hs : Iic b ∩ Ioi (0 : ℝ) = Ioc 0 b := by
      ext x
      simp [and_comm]
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, hs]
    exact hI
  have h2 : IntegrableOn (fun x : ℝ => s * (Real.exp (-x) * x ^ (α - 1))) (Ioi 0) :=
    Integrable.const_mul hG s
  have e : (fun x : ℝ =>
      ((Iic b).indicator (fun _ => (1 : ℝ)) x + s * Real.exp (-x)) * x ^ (α - 1)) =
      fun x => (Iic b).indicator (fun x => x ^ (α - 1)) x +
        s * (Real.exp (-x) * x ^ (α - 1)) := by
    funext x
    by_cases hx : x ∈ Iic b
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      ring
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
      ring
  rw [e]
  refine ⟨h1.add h2, ?_⟩
  have hs : Ioi (0 : ℝ) ∩ Iic b = Ioc 0 b := by
    ext x
    simp
  have hGam : ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (α - 1) = Real.Gamma α :=
    (Real.Gamma_eq_integral hα).symm
  rw [integral_add h1 h2, integral_const_mul, setIntegral_indicator measurableSet_Iic, hs,
    ← intervalIntegral.integral_of_le hb, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
    Real.zero_rpow hα.ne', sub_zero, hGam, Real.Gamma_add_one hα.ne']
  field_simp

/-- Integrability on the Gamma side for a polynomial test function. -/
theorem integrableOn_poly (α : ℝ) (hα : 0 < α) (p : ℝ[X]) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * p.eval (Real.exp (-x)) * x ^ (α - 1))
      (Ioi 0) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (p.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  have hm : Measurable (fun x : ℝ => Real.exp (-x) * p.eval (Real.exp (-x)) * x ^ (α - 1)) :=
    ((Real.measurable_exp.comp measurable_neg).mul
      (p.continuous.measurable.comp (Real.measurable_exp.comp measurable_neg))).mul
      (measurable_id.pow_const _)
  refine Integrable.mono' (Integrable.const_mul (Real.GammaIntegral_convergent hα) C)
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : (0 : ℝ) < x := hx
  have hy : Real.exp (-x) ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  have hb := hC _ hy
  rw [Real.norm_eq_abs] at hb ⊢
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.rpow_nonneg hx0.le _),
    mul_comm (Real.exp (-x)), mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx0.le _))

/-- A polynomial close to a continuous cut-off divided by `y`. The value `v` is
the cut-off at `y`. -/
theorem clamp_poly (a₁ a₂ δ : ℝ) (h₁ : 0 < a₁) (h₁₂ : a₁ < a₂) (hδ : 0 < δ) :
    ∃ p : ℝ[X], ∀ y ∈ Icc (0 : ℝ) 1, ∃ v : ℝ, |y * p.eval y - v| ≤ δ * y ∧ 0 ≤ v ∧ v ≤ 1 ∧
      (y ≤ a₁ → v = 0) ∧ (a₂ ≤ y → v = 1) := by
  let h : ℝ → ℝ := fun y => max 0 (min 1 ((y - a₁) / (a₂ - a₁))) / max y a₁
  have hm : ∀ y : ℝ, 0 < max y a₁ := fun y => lt_max_of_lt_right h₁
  have hc : Continuous h :=
    Continuous.div (by fun_prop) (by fun_prop) fun y => (hm y).ne'
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 h hc.continuousOn δ hδ
  refine ⟨p, fun y hy => ⟨y * h y, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [← mul_sub, abs_mul, abs_of_nonneg hy.1, mul_comm]
    exact mul_le_mul_of_nonneg_right (hp y hy).le hy.1
  · exact mul_nonneg hy.1 (div_nonneg (le_max_left _ _) (hm y).le)
  · change y * (max 0 (min 1 ((y - a₁) / (a₂ - a₁))) / max y a₁) ≤ 1
    rw [← mul_div_assoc, div_le_one (hm y)]
    calc y * max 0 (min 1 ((y - a₁) / (a₂ - a₁))) ≤ y * 1 :=
          mul_le_mul_of_nonneg_left (max_le zero_le_one (min_le_left _ _)) hy.1
      _ ≤ max y a₁ := by
          rw [mul_one]
          exact le_max_left _ _
  · intro hya
    have h0 : (y - a₁) / (a₂ - a₁) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    change y * (max 0 (min 1 ((y - a₁) / (a₂ - a₁))) / max y a₁) = 0
    rw [max_eq_left ((min_le_right _ _).trans h0), zero_div, mul_zero]
  · intro hya
    have h1 : 1 ≤ (y - a₁) / (a₂ - a₁) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hy0 : y ≠ 0 := by linarith
    change y * (max 0 (min 1 ((y - a₁) / (a₂ - a₁))) / max y a₁) = 1
    rw [min_eq_left h1, max_eq_right zero_le_one, max_eq_left (by linarith : a₁ ≤ y),
      mul_one_div_cancel hy0]

/-- A test function above the indicator of `exp (-1) ≤ y`. -/
theorem upper (α : ℝ) (hα : 0 < α) (a' : ℝ) (ha' : 1 < a') :
    ∃ p : ℝ[X],
      (∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ y * p.eval y ∧ (Real.exp (-1) ≤ y → 1 ≤ y * p.eval y)) ∧
      α * (∫ x in Ioi 0, Real.exp (-x) * p.eval (Real.exp (-x)) * x ^ (α - 1)) < a' := by
  have hu : Tendsto (fun η : ℝ => (1 + η) ^ α + 2 * η * Real.Gamma (α + 1)) (𝓝 0)
      (𝓝 ((1 + 0) ^ α + 2 * 0 * Real.Gamma (α + 1))) :=
    (((continuous_const.add continuous_id).rpow_const fun _ => Or.inr hα.le).add
      ((continuous_const.mul continuous_id).mul continuous_const)).tendsto 0
  rw [add_zero, Real.one_rpow, mul_zero, zero_mul, add_zero] at hu
  obtain ⟨η, hη, hη0⟩ := (((hu.eventually (gt_mem_nhds ha')).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hη0 : 0 < η := hη0
  obtain ⟨p, hp⟩ := clamp_poly (Real.exp (-(1 + η))) (Real.exp (-1)) η (Real.exp_pos _)
    (Real.exp_lt_exp.2 (by linarith)) hη0
  have e : ∀ y : ℝ, y * (p + Polynomial.C η).eval y = y * p.eval y + η * y := fun y => by
    rw [Polynomial.eval_add, Polynomial.eval_C]
    ring
  refine ⟨p + Polynomial.C η, fun y hy => ?_, ?_⟩
  · obtain ⟨v, hv, hv0, -, -, hvb⟩ := hp y hy
    have hv' := abs_le.1 hv
    rw [e]
    refine ⟨by linarith, fun hy1 => ?_⟩
    have := hvb hy1
    linarith
  · obtain ⟨hI, hE⟩ := integral_cmp α hα (1 + η) (2 * η) (by linarith)
    have hmono : (∫ x in Ioi 0,
        Real.exp (-x) * (p + Polynomial.C η).eval (Real.exp (-x)) * x ^ (α - 1)) ≤
        ∫ x in Ioi 0, ((Iic (1 + η)).indicator (fun _ => (1 : ℝ)) x +
          2 * η * Real.exp (-x)) * x ^ (α - 1) := by
      refine setIntegral_mono_on (integrableOn_poly α hα _) hI measurableSet_Ioi fun x hx => ?_
      have hx0 : (0 : ℝ) < x := hx
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0.le _)
      have hy : Real.exp (-x) ∈ Icc (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
      obtain ⟨v, hv, -, hv1, hva, -⟩ := hp _ hy
      have hv' := abs_le.1 hv
      rw [e]
      by_cases hxb : x ≤ 1 + η
      · rw [indicator_of_mem (show x ∈ Iic (1 + η) from hxb)]
        linarith
      · have hv0 : v = 0 := hva (Real.exp_le_exp.2 (by linarith [not_le.1 hxb]))
        rw [indicator_of_notMem (show x ∉ Iic (1 + η) from hxb)]
        linarith
    calc α * _ ≤ α * _ := mul_le_mul_of_nonneg_left hmono hα.le
      _ = _ := hE
      _ < a' := hη

/-- A test function below the indicator of `exp (-1) ≤ y`. -/
theorem lower (α : ℝ) (hα : 0 < α) (a' : ℝ) (ha' : a' < 1) :
    ∃ p : ℝ[X],
      (∀ y ∈ Icc (0 : ℝ) 1, y * p.eval y ≤ 1 ∧ (y < Real.exp (-1) → y * p.eval y ≤ 0)) ∧
      a' < α * (∫ x in Ioi 0, Real.exp (-x) * p.eval (Real.exp (-x)) * x ^ (α - 1)) := by
  have hu : Tendsto (fun η : ℝ => (1 - η) ^ α + -(2 * η) * Real.Gamma (α + 1)) (𝓝 0)
      (𝓝 ((1 - 0) ^ α + -(2 * 0) * Real.Gamma (α + 1))) :=
    (((continuous_const.sub continuous_id).rpow_const fun _ => Or.inr hα.le).add
      ((continuous_const.mul continuous_id).neg.mul continuous_const)).tendsto 0
  rw [sub_zero, Real.one_rpow, mul_zero, neg_zero, zero_mul, add_zero] at hu
  obtain ⟨η, ⟨hη, hη1⟩, hη0⟩ := ((((hu.eventually (lt_mem_nhds ha')).and
    (gt_mem_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hη0 : 0 < η := hη0
  obtain ⟨p, hp⟩ := clamp_poly (Real.exp (-1)) (Real.exp (-(1 - η))) η (Real.exp_pos _)
    (Real.exp_lt_exp.2 (by linarith)) hη0
  have e : ∀ y : ℝ, y * (p - Polynomial.C η).eval y = y * p.eval y - η * y := fun y => by
    rw [Polynomial.eval_sub, Polynomial.eval_C]
    ring
  refine ⟨p - Polynomial.C η, fun y hy => ?_, ?_⟩
  · obtain ⟨v, hv, -, hv1, hva, -⟩ := hp y hy
    have hv' := abs_le.1 hv
    rw [e]
    refine ⟨by linarith, fun hy1 => ?_⟩
    have := hva hy1.le
    linarith
  · obtain ⟨hI, hE⟩ := integral_cmp α hα (1 - η) (-(2 * η)) (by linarith)
    have hmono : (∫ x in Ioi 0, ((Iic (1 - η)).indicator (fun _ => (1 : ℝ)) x +
          -(2 * η) * Real.exp (-x)) * x ^ (α - 1)) ≤
        ∫ x in Ioi 0,
          Real.exp (-x) * (p - Polynomial.C η).eval (Real.exp (-x)) * x ^ (α - 1) := by
      refine setIntegral_mono_on hI (integrableOn_poly α hα _) measurableSet_Ioi fun x hx => ?_
      have hx0 : (0 : ℝ) < x := hx
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0.le _)
      have hy : Real.exp (-x) ∈ Icc (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
      obtain ⟨v, hv, hv0, -, -, hvb⟩ := hp _ hy
      have hv' := abs_le.1 hv
      rw [e]
      by_cases hxb : x ≤ 1 - η
      · have hv1 : v = 1 := hvb (Real.exp_le_exp.2 (by linarith))
        rw [indicator_of_mem (show x ∈ Iic (1 - η) from hxb)]
        linarith
      · rw [indicator_of_notMem (show x ∉ Iic (1 - η) from hxb)]
        linarith
    calc a' < _ := hη
      _ = _ := hE.symm
      _ ≤ α * _ := mul_le_mul_of_nonneg_left hmono hα.le

theorem exp_mem {Ω : Type} (X : Ω → ℝ) (hX0 : ∀ x, 0 ≤ X x) (t : ℝ) (ht : 0 ≤ t) (ω : Ω) :
    Real.exp (-t * X ω) ∈ Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by nlinarith [hX0 ω])⟩

section Probability

variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (X : Ω → ℝ) (hX : Measurable X) (hX0 : ∀ x, 0 ≤ X x)

include hX hX0 in
theorem integrable_comp (g : ℝ → ℝ) (hg : Continuous g) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun ω => g (Real.exp (-t * X ω))) P := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn (s := Icc (0 : ℝ) 1))
  exact Integrable.of_bound
    (hg.measurable.comp (Real.measurable_exp.comp (hX.const_mul (-t)))).aestronglyMeasurable C
    (Eventually.of_forall fun ω => hC _ (exp_mem X hX0 t ht ω))

include hX hX0 in
/-- The Laplace hypothesis extends to polynomial test functions. -/
theorem poly_tendsto (α : ℝ) (hα : 0 < α) (q : ℕ) (K : ℝ)
    (h : Tendsto (fun t : ℝ => t ^ α / (Real.log t) ^ q * ∫ x, Real.exp (-t * X x) ∂P) atTop
      (𝓝 (Real.Gamma (α + 1) * K))) (p : ℝ[X]) :
    Tendsto (fun t : ℝ => t ^ α / (Real.log t) ^ q *
        ∫ ω, Real.exp (-t * X ω) * p.eval (Real.exp (-t * X ω)) ∂P) atTop
      (𝓝 (K * (α * ∫ x in Ioi 0,
        Real.exp (-x) * p.eval (Real.exp (-x)) * x ^ (α - 1)))) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    have hJ : (∫ x in Ioi 0, Real.exp (-x) * (p + r).eval (Real.exp (-x)) * x ^ (α - 1)) =
        (∫ x in Ioi 0, Real.exp (-x) * p.eval (Real.exp (-x)) * x ^ (α - 1)) +
        ∫ x in Ioi 0, Real.exp (-x) * r.eval (Real.exp (-x)) * x ^ (α - 1) := by
      rw [← integral_add (integrableOn_poly α hα p) (integrableOn_poly α hα r)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Polynomial.eval_add]
      ring
    rw [hJ, mul_add, mul_add]
    refine (hp.add hr).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [← mul_add, ← integral_add
      (integrable_comp P X hX hX0 (fun y => y * p.eval y) (by fun_prop) t ht)
      (integrable_comp P X hX hX0 (fun y => y * r.eval y) (by fun_prop) t ht)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Polynomial.eval_add]
    ring
  | monomial n a =>
    have hs : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hd := (dilate (fun t => ∫ x, Real.exp (-t * X x) ∂P) α q _ _ hs h).const_mul a
    have hJ : (∫ x in Ioi 0, Real.exp (-x) * (Polynomial.monomial n a).eval (Real.exp (-x)) *
        x ^ (α - 1)) = a * ((1 / ((n + 1 : ℕ) : ℝ)) ^ α * Real.Gamma α) := by
      rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi hα hs, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Polynomial.eval_monomial]
      rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
      have : -x + (n : ℝ) * -x = -(((n + 1 : ℕ) : ℝ) * x) := by
        push_cast
        ring
      rw [this]
      ring
    have hlim : K * (α * (a * ((1 / ((n + 1 : ℕ) : ℝ)) ^ α * Real.Gamma α))) =
        a * (((n + 1 : ℕ) : ℝ) ^ (-α) * (Real.Gamma (α + 1) * K)) := by
      rw [Real.Gamma_add_one hα.ne', one_div, Real.inv_rpow hs.le, Real.rpow_neg hs.le]
      ring
    rw [hJ, hlim]
    refine hd.congr' (Eventually.of_forall fun t => ?_)
    rw [← mul_assoc, mul_comm a, mul_assoc, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Polynomial.eval_monomial]
    rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
    congr 2
    push_cast
    ring

include hX hX0 in
/-- The Tauberian conclusion in the variable `t = 1 / ε`. -/
theorem main_t (α : ℝ) (hα : 0 < α) (q : ℕ) (K : ℝ)
    (h : Tendsto (fun t : ℝ => t ^ α / (Real.log t) ^ q * ∫ x, Real.exp (-t * X x) ∂P) atTop
      (𝓝 (Real.Gamma (α + 1) * K))) :
    Tendsto (fun t : ℝ => t ^ α / (Real.log t) ^ q * P.real {x | X x ≤ t⁻¹}) atTop (𝓝 K) := by
  have hN : ∀ t : ℝ, 1 ≤ t → 0 ≤ t ^ α / (Real.log t) ^ q := fun t ht =>
    div_nonneg (Real.rpow_nonneg (by linarith) _) (pow_nonneg (Real.log_nonneg ht) _)
  have hK : 0 ≤ K := by
    have h0 : 0 ≤ Real.Gamma (α + 1) * K := ge_of_tendsto h (by
      filter_upwards [eventually_ge_atTop 1] with t ht
      exact mul_nonneg (hN t ht) (integral_nonneg fun ω => (Real.exp_pos _).le))
    exact (mul_nonneg_iff_of_pos_left (Real.Gamma_pos_of_pos (by linarith))).1 h0
  have hmeas : ∀ t : ℝ, MeasurableSet {x | X x ≤ t⁻¹} := fun t => hX measurableSet_Iic
  have hind : ∀ t : ℝ, Integrable ({x | X x ≤ t⁻¹}.indicator (1 : Ω → ℝ)) P := fun t =>
    (integrable_const (1 : ℝ)).indicator (hmeas t)
  have hT := poly_tendsto P X hX hX0 α hα q K h
  have hint : ∀ (p : ℝ[X]) (t : ℝ), 1 ≤ t →
      Integrable (fun ω => Real.exp (-t * X ω) * p.eval (Real.exp (-t * X ω))) P :=
    fun p t ht => integrable_comp P X hX hX0 (fun y => y * p.eval y) (by fun_prop) t (by linarith)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have hev : ∀ᶠ a' in 𝓝[<] (1 : ℝ), a < K * a' := by
      have h1 : Tendsto (fun a' : ℝ => K * a') (𝓝 1) (𝓝 (K * 1)) := tendsto_id.const_mul K
      rw [mul_one] at h1
      exact (h1.eventually (lt_mem_nhds ha)).filter_mono nhdsWithin_le_nhds
    obtain ⟨a', ha1, ha2⟩ := (hev.and self_mem_nhdsWithin).exists
    obtain ⟨p, hp, hpJ⟩ := lower α hα a' ha2
    have hlt := lt_of_lt_of_le ha1 (mul_le_mul_of_nonneg_left hpJ.le hK)
    filter_upwards [(hT p).eventually (lt_mem_nhds hlt), eventually_ge_atTop 1] with t ht ht1
    refine lt_of_lt_of_le ht (mul_le_mul_of_nonneg_left ?_ (hN t ht1))
    rw [← integral_indicator_one (hmeas t)]
    refine integral_mono (hint p t ht1) (hind t) fun ω => ?_
    obtain ⟨h1, h2⟩ := hp _ (exp_mem X hX0 t (by linarith) ω)
    by_cases hω : X ω ≤ t⁻¹
    · rw [indicator_of_mem (show ω ∈ {x | X x ≤ t⁻¹} from hω)]
      exact h1
    · rw [indicator_of_notMem (show ω ∉ {x | X x ≤ t⁻¹} from hω)]
      refine h2 (Real.exp_lt_exp.2 ?_)
      have ht0 : 0 < t := by linarith
      have := mul_lt_mul_of_pos_left (not_le.1 hω) ht0
      rw [mul_inv_cancel₀ ht0.ne'] at this
      linarith
  · have hev : ∀ᶠ a' in 𝓝[>] (1 : ℝ), K * a' < a := by
      have h1 : Tendsto (fun a' : ℝ => K * a') (𝓝 1) (𝓝 (K * 1)) := tendsto_id.const_mul K
      rw [mul_one] at h1
      exact (h1.eventually (gt_mem_nhds ha)).filter_mono nhdsWithin_le_nhds
    obtain ⟨a', ha1, ha2⟩ := (hev.and self_mem_nhdsWithin).exists
    obtain ⟨p, hp, hpJ⟩ := upper α hα a' ha2
    have hlt := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpJ.le hK) ha1
    filter_upwards [(hT p).eventually (gt_mem_nhds hlt), eventually_ge_atTop 1] with t ht ht1
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (hN t ht1)) ht
    rw [← integral_indicator_one (hmeas t)]
    refine integral_mono (hind t) (hint p t ht1) fun ω => ?_
    obtain ⟨h1, h2⟩ := hp _ (exp_mem X hX0 t (by linarith) ω)
    by_cases hω : X ω ≤ t⁻¹
    · rw [indicator_of_mem (show ω ∈ {x | X x ≤ t⁻¹} from hω)]
      refine h2 (Real.exp_le_exp.2 ?_)
      have ht0 : 0 < t := by linarith
      have := mul_le_mul_of_nonneg_left hω ht0.le
      rw [mul_inv_cancel₀ ht0.ne'] at this
      linarith
    · rw [indicator_of_notMem (show ω ∉ {x | X x ≤ t⁻¹} from hω)]
      exact h1

end Probability

end OMA.P_arxiv_2611_22414_R1_H3

open Filter MeasureTheory Topology in
theorem OMA.solution : OMA.R_arxiv_2611_22414_R1.H3 := by
  intro Ω _ P hP X hX hX0 α hα q K h
  have h2 := (OMA.P_arxiv_2611_22414_R1_H3.main_t P X hX hX0 α hα q K h).comp
    tendsto_inv_nhdsGT_zero
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : (0 : ℝ) < ε := hε
  simp only [Function.comp_apply, one_div, inv_inv]
  rw [Real.inv_rpow hε0.le]
  ring
