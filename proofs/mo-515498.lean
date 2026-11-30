import OMAStatements.S_mo_515498
import Mathlib
-- Credit: @LordMike

namespace MO515

/-- From `p ^ 2 = q ^ 2` with `0 ≤ p` and `0 < q` we get `p = q`. -/
lemma sq_cancel {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (h : p ^ 2 = q ^ 2) : p = q := by
  have h2 : (p - q) * (p + q) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · linarith
  · linarith

/-- The algebraic heart, in the square roots `s, t, r` of the radii `a, c, b`. -/
lemma core (s t r x w h : ℝ) (hs : 0 < s) (ht : 0 < t) (hr : 0 < r)
    (hh : 2 * h = (s + t) ^ 2) (hAB : x + w - s ^ 2 = 2 * s * r) (hBC : w - t ^ 2 - x = 2 * r * t)
    (hBO : x ^ 2 + (h - r ^ 2) ^ 2 = (r ^ 2) ^ 2)
    (hxu : x * (w - s ^ 2) = (h - s ^ 2) * (h - r ^ 2)) :
    (w - s ^ 2) ^ 2 + (h - s ^ 2) ^ 2 = h ^ 2 := by
  have hst : s * t ≠ 0 := (mul_pos hs ht).ne'
  have hs0 : s ≠ 0 := hs.ne'
  have ht0 : t ≠ 0 := ht.ne'
  have hh' : h = (s + t) ^ 2 / 2 := by linarith
  have hx : x = (s - t) * (r + (s + t) / 2) := by linarith
  have hw : w = (s - t) * (r + (s + t) / 2) + t ^ 2 + 2 * r * t := by linarith
  -- `B` through the centre gives `r` in terms of `s, t`
  have h1 : (2 * r + s + t) * ((s + t) * (s ^ 2 + t ^ 2) - 4 * r * s * t) = 0 := by
    rw [hx, hh'] at hBO
    linear_combination 2 * hBO
  have h2 : (s + t) * (s ^ 2 + t ^ 2) - 4 * r * s * t = 0 := by
    rcases mul_eq_zero.mp h1 with h3 | h3
    · linarith
    · exact h3
  have hr' : r = (s + t) * (s ^ 2 + t ^ 2) / (4 * s * t) := by
    field_simp
    linarith
  -- the sextic satisfied by `s, t`
  have hG : (s ^ 6 + 2 * s ^ 5 * t + 9 * s ^ 4 * t ^ 2 - 4 * s ^ 3 * t ^ 3 - 9 * s ^ 2 * t ^ 4
      - 6 * s * t ^ 5 - t ^ 6) * (s + t) ^ 2 = 0 := by
    have e : (s ^ 6 + 2 * s ^ 5 * t + 9 * s ^ 4 * t ^ 2 - 4 * s ^ 3 * t ^ 3 - 9 * s ^ 2 * t ^ 4
        - 6 * s * t ^ 5 - t ^ 6) * (s + t) ^ 2 =
        32 * s ^ 2 * t ^ 2 * (x * (w - s ^ 2) - (h - s ^ 2) * (h - r ^ 2)) := by
      rw [hw, hx, hh', hr']
      field_simp
      ring
    rw [e, hxu]
    ring
  have hG' : s ^ 6 + 2 * s ^ 5 * t + 9 * s ^ 4 * t ^ 2 - 4 * s ^ 3 * t ^ 3 - 9 * s ^ 2 * t ^ 4
      - 6 * s * t ^ 5 - t ^ 6 = 0 := by
    rcases mul_eq_zero.mp hG with h3 | h3
    · exact h3
    · have : 0 < (s + t) ^ 2 := by positivity
      linarith
  have e2 : 16 * s ^ 2 * t ^ 2 * ((w - s ^ 2) ^ 2 + (h - s ^ 2) ^ 2 - h ^ 2) =
      (s ^ 6 + 2 * s ^ 5 * t + 9 * s ^ 4 * t ^ 2 - 4 * s ^ 3 * t ^ 3 - 9 * s ^ 2 * t ^ 4
        - 6 * s * t ^ 5 - t ^ 6) * (s ^ 2 - 2 * s * t - t ^ 2) := by
    rw [hw, hh', hr']
    field_simp
    ring
  rw [hG', zero_mul] at e2
  have hpos : (16 * s ^ 2 * t ^ 2 : ℝ) ≠ 0 := by positivity
  have := (mul_eq_zero.mp e2).resolve_left hpos
  linarith

/-- The statement in plain real coordinates with squared distances. -/
lemma coords (w h a b c x : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hah : a < h) (hch : c < h)
    (hl : -w + a < x) (hr : x < w - c)
    (hAB : (-w + a - x) ^ 2 + (h - a - (h - b)) ^ 2 = (a + b) ^ 2)
    (hBC : (x - (w - c)) ^ 2 + (h - b - (h - c)) ^ 2 = (b + c) ^ 2)
    (hBA : (x - (w - a)) ^ 2 + (h - b - -(h - a)) ^ 2 = (a + b) ^ 2)
    (hAC : (-w + a - (-w + c)) ^ 2 + (h - a - -(h - c)) ^ 2 = (a + c) ^ 2)
    (hBO : x ^ 2 + (h - b) ^ 2 = b ^ 2) :
    (-w + a - (w - a)) ^ 2 + (h - a - -(h - a)) ^ 2 = (2 * h) ^ 2 := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ a = s ^ 2 :=
    ⟨Real.sqrt a, Real.sqrt_pos.mpr ha, (Real.sq_sqrt ha.le).symm⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 < t ∧ c = t ^ 2 :=
    ⟨Real.sqrt c, Real.sqrt_pos.mpr hc, (Real.sq_sqrt hc.le).symm⟩
  obtain ⟨r, hr0, rfl⟩ : ∃ r : ℝ, 0 < r ∧ b = r ^ 2 :=
    ⟨Real.sqrt b, Real.sqrt_pos.mpr hb, (Real.sq_sqrt hb.le).symm⟩
  have k1 : 2 * h - s ^ 2 - t ^ 2 = 2 * s * t :=
    sq_cancel (by linarith) (by positivity) (by linear_combination hAC)
  have k2 : x + w - s ^ 2 = 2 * s * r :=
    sq_cancel (by linarith) (by positivity) (by linear_combination hAB)
  have k3 : w - t ^ 2 - x = 2 * r * t :=
    sq_cancel (by linarith) (by positivity) (by linear_combination hBC)
  have k4 : x * (w - s ^ 2) = (h - s ^ 2) * (h - r ^ 2) := by
    linear_combination (hAB - hBA) / 4
  have := core s t r x w h hs ht hr0 (by linear_combination k1) k2 k3 hBO k4
  linear_combination 4 * this

lemma dist2 (p q u v : ℝ) :
    dist (!₂[p, q] : EuclideanSpace ℝ (Fin 2)) !₂[u, v] = Real.sqrt ((p - u) ^ 2 + (q - v) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma sq_of_dist {p q u v d : ℝ}
    (h : dist (!₂[p, q] : EuclideanSpace ℝ (Fin 2)) !₂[u, v] = d) (_hd : 0 ≤ d) :
    (p - u) ^ 2 + (q - v) ^ 2 = d ^ 2 := by
  rw [dist2] at h
  rw [← h, Real.sq_sqrt (by positivity)]

theorem top : ∀ w h a b c x : ℝ, 0 < a → 0 < b → 0 < c → a < h → c < h → -w + a < x → x < w - c →
    dist (!₂[-w + a, h - a] : EuclideanSpace ℝ (Fin 2)) !₂[x, h - b] = a + b →
    dist (!₂[x, h - b] : EuclideanSpace ℝ (Fin 2)) !₂[w - c, h - c] = b + c →
    dist (!₂[x, h - b] : EuclideanSpace ℝ (Fin 2)) !₂[w - a, -(h - a)] = a + b →
    dist (!₂[-w + a, h - a] : EuclideanSpace ℝ (Fin 2)) !₂[-w + c, -(h - c)] = a + c →
    dist (!₂[x, h - b] : EuclideanSpace ℝ (Fin 2)) 0 = b →
    dist (!₂[-w + a, h - a] : EuclideanSpace ℝ (Fin 2)) !₂[w - a, -(h - a)] = 2 * h := by
  intro w h a b c x ha hb hc hah hch hl hr hAB hBC hBA hAC hBO
  have hBO' : x ^ 2 + (h - b) ^ 2 = b ^ 2 := by
    have e : (0 : EuclideanSpace ℝ (Fin 2)) = !₂[(0 : ℝ), 0] := by
      ext i; fin_cases i <;> simp
    rw [e] at hBO
    have := sq_of_dist hBO hb.le
    linear_combination this
  have key := coords w h a b c x ha hb hc hah hch hl hr (sq_of_dist hAB (by linarith))
    (sq_of_dist hBC (by linarith)) (sq_of_dist hBA (by linarith)) (sq_of_dist hAC (by linarith)) hBO'
  rw [dist2, key]
  exact Real.sqrt_sq (by linarith)

end MO515

theorem OMA.solution : type_of% @OMA.S_mo_515498.main := MO515.top
