import OMAStatements.S_mo_477497
import Mathlib
-- Credit: @LordMike

namespace MO477

noncomputable def n_t (b c : ℝ) : ℝ := c * (1 - b) / (c - b)

noncomputable def n_X1 (x y b c : ℝ) : ℝ :=
  ((x - x ^ 2 - y ^ 2) * ((b - c * x) * ((1 - b) - (1 - c) * x) + c * (1 - c) * y ^ 2) - y * (y * (c - b))) /
    (4 * y ^ 2 * (b - c))

noncomputable def n_X2 (x y b c : ℝ) : ℝ :=
  ((x - x ^ 2 - y ^ 2) * (y * (c - b)) + y * ((b - c * x) * ((1 - b) - (1 - c) * x) + c * (1 - c) * y ^ 2)) /
    (4 * y ^ 2 * (b - c))

lemma n_cancel {k v e : ℝ} (hk : k ≠ 0) (h : k * (v - e) = 0) : v = e :=
  sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hk)

lemma n_iP (x y b c X1 X2 p2 : ℝ) (hy : y ≠ 0) (hbc : b ≠ c) (hX1 : X1 = n_X1 x y b c)
    (hX2 : X2 = n_X2 x y b c) (hp2 : p2 = (x ^ 2 + y ^ 2 - x) / (2 * y)) :
    (1 / 2) ^ 2 + p2 ^ 2 = 2 * (1 / 2 * X1 + p2 * X2) := by
  have h : b - c ≠ 0 := sub_ne_zero.mpr hbc
  subst hX1 hX2 hp2
  unfold n_X1 n_X2
  field_simp
  ring

lemma n_iQ (x y b c X1 X2 q2 : ℝ) (hy : y ≠ 0) (hbc : b ≠ c) (hX1 : X1 = n_X1 x y b c)
    (hX2 : X2 = n_X2 x y b c) (hq2 : q2 = (c * (x ^ 2 + y ^ 2) - b * x) / (2 * y)) :
    (b / 2) ^ 2 + q2 ^ 2 = 2 * (b / 2 * X1 + q2 * X2) := by
  have h : b - c ≠ 0 := sub_ne_zero.mpr hbc
  subst hX1 hX2 hq2
  unfold n_X1 n_X2
  field_simp
  ring

lemma n_iR (x y b c t X2 p2 q2 r2 : ℝ) (hy : y ≠ 0) (hbc : b ≠ c) (ht : t = n_t b c)
    (hX2 : X2 = n_X2 x y b c) (hp2 : p2 = (x ^ 2 + y ^ 2 - x) / (2 * y))
    (hq2 : q2 = (c * (x ^ 2 + y ^ 2) - b * x) / (2 * y))
    (hr2 : r2 = (t * ((x - 1) ^ 2 + y ^ 2) - (b - 1) * (x - 1)) / (2 * y)) :
    (p2 + q2 - r2) ^ 2 = 2 * ((p2 + q2 - r2) * X2) := by
  have h : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have h' : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  subst hX2 hp2 hq2 hr2 ht
  unfold n_X2 n_t
  field_simp
  ring

lemma n_iS (x y b c t X1 X2 p2 q2 s1 s2 : ℝ) (hy : y ≠ 0) (hbc : b ≠ c) (ht : t = n_t b c)
    (hX1 : X1 = n_X1 x y b c) (hX2 : X2 = n_X2 x y b c) (hp2 : p2 = (x ^ 2 + y ^ 2 - x) / (2 * y))
    (hq2 : q2 = (c * (x ^ 2 + y ^ 2) - b * x) / (2 * y))
    (hs1 : s1 = ((1 + c) * (x ^ 2 + y ^ 2) - ((x - 1) * (x + 1 + t * (x - 1)) + (1 + t) * y ^ 2)) / 2)
    (hs2 : s2 = ((1 - x) * ((1 + c) * (x ^ 2 + y ^ 2)) +
      x * ((x - 1) * (x + 1 + t * (x - 1)) + (1 + t) * y ^ 2)) / (2 * y)) :
    (1 / 2 + b / 2 - s1) ^ 2 + (p2 + q2 - s2) ^ 2 =
      2 * ((1 / 2 + b / 2 - s1) * X1 + (p2 + q2 - s2) * X2) := by
  have h : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have h' : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  subst hX1 hX2 hp2 hq2 hs1 hs2 ht
  unfold n_X1 n_X2 n_t
  field_simp
  ring

lemma n_iF (x y b c t X1 X2 p2 q2 r2 s1 s2 : ℝ) (hy : y ≠ 0) (hbc : b ≠ c) (ht : t = n_t b c)
    (hX1 : X1 = n_X1 x y b c) (hX2 : X2 = n_X2 x y b c) (hp2 : p2 = (x ^ 2 + y ^ 2 - x) / (2 * y))
    (hq2 : q2 = (c * (x ^ 2 + y ^ 2) - b * x) / (2 * y))
    (hr2 : r2 = (t * ((x - 1) ^ 2 + y ^ 2) - (b - 1) * (x - 1)) / (2 * y))
    (hs1 : s1 = ((1 + c) * (x ^ 2 + y ^ 2) - ((x - 1) * (x + 1 + t * (x - 1)) + (1 + t) * y ^ 2)) / 2)
    (hs2 : s2 = ((1 - x) * ((1 + c) * (x ^ 2 + y ^ 2)) +
      x * ((x - 1) * (x + 1 + t * (x - 1)) + (1 + t) * y ^ 2)) / (2 * y)) :
    (s1 - (1 + t * (x - 1))) ^ 2 + (r2 + s2 - p2 - q2 - t * y) ^ 2 +
      2 * ((s1 - (1 + t * (x - 1))) * X1 + (r2 + s2 - p2 - q2 - t * y) * X2) = 0 := by
  have h : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have h' : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  subst hX1 hX2 hp2 hq2 hr2 hs1 hs2 ht
  unfold n_X1 n_X2 n_t
  field_simp
  ring

theorem norm (x y b c f1 f2 p1 p2 q1 q2 r1 r2 s1 s2 : ℝ)
    (hy : y ≠ 0) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hbc : b ≠ c)
    (hF1 : (x - 1) * f2 - y * (f1 - 1) = 0)
    (hF2 : (c * x - b) * f2 - c * y * (f1 - b) = 0)
    (h1a : p1 ^ 2 + p2 ^ 2 = (p1 - 1) ^ 2 + p2 ^ 2)
    (h1d : p1 ^ 2 + p2 ^ 2 = (p1 - x) ^ 2 + (p2 - y) ^ 2)
    (h2b : q1 ^ 2 + q2 ^ 2 = (q1 - b) ^ 2 + q2 ^ 2)
    (h2c : q1 ^ 2 + q2 ^ 2 = (q1 - c * x) ^ 2 + (q2 - c * y) ^ 2)
    (h3a : (r1 - f1) ^ 2 + (r2 - f2) ^ 2 = (r1 - 1) ^ 2 + r2 ^ 2)
    (h3b : (r1 - f1) ^ 2 + (r2 - f2) ^ 2 = (r1 - b) ^ 2 + r2 ^ 2)
    (h4c : (s1 - f1) ^ 2 + (s2 - f2) ^ 2 = (s1 - c * x) ^ 2 + (s2 - c * y) ^ 2)
    (h4d : (s1 - f1) ^ 2 + (s2 - f2) ^ 2 = (s1 - x) ^ 2 + (s2 - y) ^ 2) :
    ∃ X1 X2 Y1 Y2 Z1 Z2 ρ : ℝ,
      X1 ^ 2 + X2 ^ 2 = ρ ∧ (X1 - p1) ^ 2 + (X2 - p2) ^ 2 = ρ ∧ (X1 - q1) ^ 2 + (X2 - q2) ^ 2 = ρ ∧
      (Y1 - f1) ^ 2 + (Y2 - f2) ^ 2 = ρ ∧ (Y1 - r1) ^ 2 + (Y2 - r2) ^ 2 = ρ ∧ (Y1 - s1) ^ 2 + (Y2 - s2) ^ 2 = ρ ∧
      (Z1 - p1) ^ 2 + (Z2 - p2) ^ 2 = ρ ∧ (Z1 - q1) ^ 2 + (Z2 - q2) ^ 2 = ρ ∧
      (Z1 - r1) ^ 2 + (Z2 - r2) ^ 2 = ρ ∧ (Z1 - s1) ^ 2 + (Z2 - s2) ^ 2 = ρ := by
  have hy2 : (2 : ℝ) * y ≠ 0 := mul_ne_zero two_ne_zero hy
  have hcb : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  obtain ⟨t, ht⟩ : ∃ t, t = n_t b c := ⟨_, rfl⟩
  have ht' : t * (c - b) = c * (1 - b) := by rw [ht]; unfold n_t; field_simp
  have ht0 : t ≠ 0 := by
    rw [ht]; exact div_ne_zero (mul_ne_zero hc0 (sub_ne_zero.mpr hb1.symm)) hcb
  have ht1 : 1 - t ≠ 0 := by
    intro h
    have : b * (c - 1) = 0 := by linear_combination (c - b) * h + ht'
    rcases mul_eq_zero.mp this with h' | h'
    · exact hb0 h'
    · exact hc1 (sub_eq_zero.mp h')
  have hp1 : p1 = 1 / 2 := by linear_combination h1a / 2
  have hp2 : p2 = (x ^ 2 + y ^ 2 - x) / (2 * y) :=
    eq_div_of_mul_eq hy2 (by linear_combination h1d - x * h1a)
  have hq1 : q1 = b / 2 := n_cancel hb0 (by linear_combination h2b / 2)
  have hq2 : q2 = (c * (x ^ 2 + y ^ 2) - b * x) / (2 * y) :=
    eq_div_of_mul_eq hy2 (n_cancel hc0 (by linear_combination h2c - 2 * c * x * hq1))
  have hf2 : f2 = t * y := n_cancel hcb (by linear_combination hF2 - c * hF1 - y * ht')
  have hf1 : f1 = 1 + t * (x - 1) := n_cancel hy (by linear_combination -hF1 + (x - 1) * hf2)
  have hr1 : r1 = (1 + b) / 2 :=
    n_cancel (sub_ne_zero.mpr hb1) (by linear_combination (h3b - h3a) / 2)
  subst hp1 hq1 hf1 hf2 hr1
  have hr2 : r2 = (t * ((x - 1) ^ 2 + y ^ 2) - (b - 1) * (x - 1)) / (2 * y) :=
    eq_div_of_mul_eq hy2 (n_cancel ht0 (by linear_combination -h3a))
  have E1 : 2 * (s1 * x + s2 * y) = (1 + c) * (x ^ 2 + y ^ 2) :=
    n_cancel (sub_ne_zero.mpr hc1.symm) (by linear_combination h4d - h4c)
  have E2 : 2 * (s1 * (x - 1) + s2 * y) = (x - 1) * (x + 1 + t * (x - 1)) + (1 + t) * y ^ 2 :=
    n_cancel ht1 (by linear_combination h4d)
  have hs1 : s1 = ((1 + c) * (x ^ 2 + y ^ 2) - ((x - 1) * (x + 1 + t * (x - 1)) + (1 + t) * y ^ 2)) / 2 := by
    linear_combination (E1 - E2) / 2
  have hs2 : s2 = ((1 - x) * ((1 + c) * (x ^ 2 + y ^ 2)) +
      x * ((x - 1) * (x + 1 + t * (x - 1)) + (1 + t) * y ^ 2)) / (2 * y) :=
    eq_div_of_mul_eq hy2 (by linear_combination (1 - x) * E1 + x * E2)
  obtain ⟨X1, hX1⟩ : ∃ X1, X1 = n_X1 x y b c := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X2, X2 = n_X2 x y b c := ⟨_, rfl⟩
  have iP := n_iP x y b c X1 X2 p2 hy hbc hX1 hX2 hp2
  have iQ := n_iQ x y b c X1 X2 q2 hy hbc hX1 hX2 hq2
  have iR := n_iR x y b c t X2 p2 q2 r2 hy hbc ht hX2 hp2 hq2 hr2
  have iS := n_iS x y b c t X1 X2 p2 q2 s1 s2 hy hbc ht hX1 hX2 hp2 hq2 hs1 hs2
  have iF := n_iF x y b c t X1 X2 p2 q2 r2 s1 s2 hy hbc ht hX1 hX2 hp2 hq2 hr2 hs1 hs2
  refine ⟨X1, X2, (1 + b) / 2 + s1 - (1 / 2 + b / 2 - X1), r2 + s2 - (p2 + q2 - X2),
    1 / 2 + b / 2 - X1, p2 + q2 - X2, X1 ^ 2 + X2 ^ 2, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination iP
  · linear_combination iQ
  · linear_combination iF
  · linear_combination iS
  · linear_combination iR
  · linear_combination iQ
  · linear_combination iP
  · linear_combination iR
  · linear_combination iS


-- END OF SORRY-ED COPY

/-- Normalised coordinates: complex division of T - E by u. -/
theorem s_div (u1 u2 e1 e2 t1 t2 : ℝ) (hN : u1 ^ 2 + u2 ^ 2 ≠ 0) :
    ∃ x y : ℝ, t1 = e1 + u1 * x - u2 * y ∧ t2 = e2 + u2 * x + u1 * y :=
  ⟨(u1 * (t1 - e1) + u2 * (t2 - e2)) / (u1 ^ 2 + u2 ^ 2),
    (u1 * (t2 - e2) - u2 * (t1 - e1)) / (u1 ^ 2 + u2 ^ 2), by field_simp; ring, by field_simp; ring⟩

theorem coords (a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f1 f2 p1 p2 q1 q2 r1 r2 s1 s2 : ℝ)
    (hE1 : (b1 - a1) * (e2 - a2) - (b2 - a2) * (e1 - a1) = 0)
    (hE2 : (d1 - c1) * (e2 - c2) - (d2 - c2) * (e1 - c1) = 0)
    (hF1 : (d1 - a1) * (f2 - a2) - (d2 - a2) * (f1 - a1) = 0)
    (hF2 : (c1 - b1) * (f2 - b2) - (c2 - b2) * (f1 - b1) = 0)
    (n1 : (a1 - e1) * (d2 - e2) - (a2 - e2) * (d1 - e1) ≠ 0)
    (n2 : (b1 - e1) * (c2 - e2) - (b2 - e2) * (c1 - e1) ≠ 0)
    (n3 : (a1 - f1) * (b2 - f2) - (a2 - f2) * (b1 - f1) ≠ 0)
    (n4 : (c1 - f1) * (d2 - f2) - (c2 - f2) * (d1 - f1) ≠ 0)
    (h1a : (p1 - e1) ^ 2 + (p2 - e2) ^ 2 = (p1 - a1) ^ 2 + (p2 - a2) ^ 2)
    (h1d : (p1 - e1) ^ 2 + (p2 - e2) ^ 2 = (p1 - d1) ^ 2 + (p2 - d2) ^ 2)
    (h2b : (q1 - e1) ^ 2 + (q2 - e2) ^ 2 = (q1 - b1) ^ 2 + (q2 - b2) ^ 2)
    (h2c : (q1 - e1) ^ 2 + (q2 - e2) ^ 2 = (q1 - c1) ^ 2 + (q2 - c2) ^ 2)
    (h3a : (r1 - f1) ^ 2 + (r2 - f2) ^ 2 = (r1 - a1) ^ 2 + (r2 - a2) ^ 2)
    (h3b : (r1 - f1) ^ 2 + (r2 - f2) ^ 2 = (r1 - b1) ^ 2 + (r2 - b2) ^ 2)
    (h4c : (s1 - f1) ^ 2 + (s2 - f2) ^ 2 = (s1 - c1) ^ 2 + (s2 - c2) ^ 2)
    (h4d : (s1 - f1) ^ 2 + (s2 - f2) ^ 2 = (s1 - d1) ^ 2 + (s2 - d2) ^ 2) :
    ∃ X1 X2 Y1 Y2 Z1 Z2 ρ : ℝ,
      (X1 - e1) ^ 2 + (X2 - e2) ^ 2 = ρ ∧ (X1 - p1) ^ 2 + (X2 - p2) ^ 2 = ρ ∧ (X1 - q1) ^ 2 + (X2 - q2) ^ 2 = ρ ∧
      (Y1 - f1) ^ 2 + (Y2 - f2) ^ 2 = ρ ∧ (Y1 - r1) ^ 2 + (Y2 - r2) ^ 2 = ρ ∧ (Y1 - s1) ^ 2 + (Y2 - s2) ^ 2 = ρ ∧
      (Z1 - p1) ^ 2 + (Z2 - p2) ^ 2 = ρ ∧ (Z1 - q1) ^ 2 + (Z2 - q2) ^ 2 = ρ ∧
      (Z1 - r1) ^ 2 + (Z2 - r2) ^ 2 = ρ ∧ (Z1 - s1) ^ 2 + (Z2 - s2) ^ 2 = ρ := by
  obtain ⟨u1, u2, rfl, rfl⟩ : ∃ u1 u2 : ℝ, a1 = e1 + u1 ∧ a2 = e2 + u2 :=
    ⟨a1 - e1, a2 - e2, by ring, by ring⟩
  have hN : u1 ^ 2 + u2 ^ 2 ≠ 0 := by
    intro h
    have h1 : u1 ^ 2 = 0 := by linarith [sq_nonneg u1, sq_nonneg u2]
    have h2 : u2 ^ 2 = 0 := by linarith [sq_nonneg u1, sq_nonneg u2]
    rw [pow_eq_zero_iff two_ne_zero] at h1 h2
    subst h1 h2
    exact n1 (by ring)
  obtain ⟨bx, bz, rfl, rfl⟩ := s_div u1 u2 e1 e2 b1 b2 hN
  obtain ⟨cx, cy, rfl, rfl⟩ := s_div u1 u2 e1 e2 c1 c2 hN
  obtain ⟨dx, dy, rfl, rfl⟩ := s_div u1 u2 e1 e2 d1 d2 hN
  obtain ⟨fx, fy, rfl, rfl⟩ := s_div u1 u2 e1 e2 f1 f2 hN
  obtain ⟨px, py, rfl, rfl⟩ := s_div u1 u2 e1 e2 p1 p2 hN
  obtain ⟨qx, qy, rfl, rfl⟩ := s_div u1 u2 e1 e2 q1 q2 hN
  obtain ⟨rx, ry, rfl, rfl⟩ := s_div u1 u2 e1 e2 r1 r2 hN
  obtain ⟨sx, sy, rfl, rfl⟩ := s_div u1 u2 e1 e2 s1 s2 hN
  have hy : dy ≠ 0 := by
    intro h
    subst h
    exact n1 (by ring)
  have hbz : bz = 0 := by
    have h : (u1 ^ 2 + u2 ^ 2) * bz = 0 := by linear_combination hE1
    exact (mul_eq_zero.1 h).resolve_left hN
  subst hbz
  have hcd : dy * cx - dx * cy = 0 := by
    have h : (u1 ^ 2 + u2 ^ 2) * (dy * cx - dx * cy) = 0 := by linear_combination hE2
    exact (mul_eq_zero.1 h).resolve_left hN
  obtain ⟨c, rfl, rfl⟩ : ∃ c : ℝ, cx = c * dx ∧ cy = c * dy :=
    ⟨cy / dy, by rw [div_mul_eq_mul_div, eq_div_iff hy]; linear_combination hcd,
      (div_mul_cancel₀ cy hy).symm⟩
  have hb0 : bx ≠ 0 := by
    rintro rfl
    exact n2 (by ring)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact n2 (by ring)
  have hb1 : bx ≠ 1 := by
    rintro rfl
    exact n3 (by ring)
  have hc1 : c ≠ 1 := by
    rintro rfl
    exact n4 (by ring)
  have hF1' : (dx - 1) * fy - dy * (fx - 1) = 0 :=
    mul_left_cancel₀ hN (by linear_combination hF1)
  have hF2' : (c * dx - bx) * fy - c * dy * (fx - bx) = 0 :=
    mul_left_cancel₀ hN (by linear_combination hF2)
  have hbc : bx ≠ c := by
    intro h
    have key : bx * dy * (bx - 1) = 0 := by
      linear_combination hF2' - bx * hF1' + (bx * dy + dx * fy - dy * fx) * h
    simp [hb0, hy, sub_eq_zero, hb1] at key
  obtain ⟨X1, X2, Y1, Y2, Z1, Z2, ρ, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ :=
    norm dx dy bx c fx fy px py qx qy rx ry sx sy hy hb0 hb1 hc0 hc1 hbc hF1' hF2'
      (mul_left_cancel₀ hN (by linear_combination h1a))
      (mul_left_cancel₀ hN (by linear_combination h1d))
      (mul_left_cancel₀ hN (by linear_combination h2b))
      (mul_left_cancel₀ hN (by linear_combination h2c))
      (mul_left_cancel₀ hN (by linear_combination h3a))
      (mul_left_cancel₀ hN (by linear_combination h3b))
      (mul_left_cancel₀ hN (by linear_combination h4c))
      (mul_left_cancel₀ hN (by linear_combination h4d))
  refine ⟨e1 + u1 * X1 - u2 * X2, e2 + u2 * X1 + u1 * X2, e1 + u1 * Y1 - u2 * Y2,
    e2 + u2 * Y1 + u1 * Y2, e1 + u1 * Z1 - u2 * Z2, e2 + u2 * Z1 + u1 * Z2, (u1 ^ 2 + u2 ^ 2) * ρ,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (u1 ^ 2 + u2 ^ 2) * k1
  · linear_combination (u1 ^ 2 + u2 ^ 2) * k2
  · linear_combination (u1 ^ 2 + u2 ^ 2) * k3
  · linear_combination (u1 ^ 2 + u2 ^ 2) * k4
  · linear_combination (u1 ^ 2 + u2 ^ 2) * k5
  · linear_combination (u1 ^ 2 + u2 ^ 2) * k6
  · linear_combination (u1 ^ 2 + u2 ^ 2) * k7
  · linear_combination (u1 ^ 2 + u2 ^ 2) * k8
  · linear_combination (u1 ^ 2 + u2 ^ 2) * k9
  · linear_combination (u1 ^ 2 + u2 ^ 2) * k10


-- END OF SORRY-ED COPY

theorem t_dist (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem t_sq {p q r s : EuclideanSpace ℝ (Fin 2)} (h : dist p q = dist r s) :
    (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = (r 0 - s 0) ^ 2 + (r 1 - s 1) ^ 2 := by
  rw [t_dist, t_dist] at h
  exact (Real.sqrt_inj (by positivity) (by positivity)).1 h

theorem t_lm (P Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap P Q t : EuclideanSpace ℝ (Fin 2)) i = P i + t * (Q i - P i) := by
  rw [AffineMap.lineMap_apply]
  simp
  ring

theorem t_line {P Q T : EuclideanSpace ℝ (Fin 2)} (h : T ∈ line[ℝ, P, Q]) :
    (Q 0 - P 0) * (T 1 - P 1) - (Q 1 - P 1) * (T 0 - P 0) = 0 := by
  obtain ⟨r, hr⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).mp h
  rw [← hr, t_lm, t_lm]
  ring

theorem t_mem {P Q T : EuclideanSpace ℝ (Fin 2)} (hP : P ≠ T)
    (h : (P 0 - T 0) * (Q 1 - T 1) - (P 1 - T 1) * (Q 0 - T 0) = 0) : Q ∈ line[ℝ, T, P] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  by_cases h0 : P 0 - T 0 = 0
  · have h1 : P 1 - T 1 ≠ 0 := by
      intro h1
      apply hP
      ext i
      fin_cases i <;> simp <;> linarith
    refine ⟨(Q 1 - T 1) / (P 1 - T 1), ?_⟩
    ext i
    fin_cases i
    · simp only [t_lm]
      simp
      rw [h0] at h ⊢
      have : Q 0 - T 0 = 0 := by
        rcases mul_eq_zero.mp (show (P 1 - T 1) * (Q 0 - T 0) = 0 by linarith) with h2 | h2
        · exact absurd h2 h1
        · exact h2
      linarith
    · simp only [t_lm]
      simp
      field_simp
      ring
  · refine ⟨(Q 0 - T 0) / (P 0 - T 0), ?_⟩
    ext i
    fin_cases i
    · simp only [t_lm]
      simp
      field_simp
      ring
    · simp only [t_lm]
      simp
      field_simp
      linear_combination -h

theorem t_ai {T P Q : EuclideanSpace ℝ (Fin 2)} (h : AffineIndependent ℝ ![T, P, Q]) :
    (P 0 - T 0) * (Q 1 - T 1) - (P 1 - T 1) * (Q 0 - T 0) ≠ 0 := by
  intro hc
  rw [affineIndependent_iff_not_collinear_set] at h
  apply h
  by_cases hP : P = T
  · subst hP
    rw [Set.insert_eq_of_mem (by simp)]
    exact collinear_pair ℝ P Q
  · have e : ({T, P, Q} : Set (EuclideanSpace ℝ (Fin 2))) = {Q, T, P} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [e]
    exact collinear_insert_of_mem_affineSpan_pair (t_mem hP hc)

theorem top : ∀ (A B C D E F O₁ O₂ O₃ O₄ : EuclideanSpace ℝ (Fin 2)),
    E ∈ line[ℝ, A, B] → E ∈ line[ℝ, C, D] → F ∈ line[ℝ, A, D] → F ∈ line[ℝ, B, C] →
    AffineIndependent ℝ ![E, A, D] → AffineIndependent ℝ ![E, B, C] →
    AffineIndependent ℝ ![F, A, B] → AffineIndependent ℝ ![F, C, D] →
    (dist O₁ E = dist O₁ A ∧ dist O₁ E = dist O₁ D) → (dist O₂ E = dist O₂ B ∧ dist O₂ E = dist O₂ C) →
    (dist O₃ F = dist O₃ A ∧ dist O₃ F = dist O₃ B) → (dist O₄ F = dist O₄ C ∧ dist O₄ F = dist O₄ D) →
    ∃ X Y Z : EuclideanSpace ℝ (Fin 2), ∃ R : ℝ,
      dist X E = R ∧ dist X O₁ = R ∧ dist X O₂ = R ∧ dist Y F = R ∧ dist Y O₃ = R ∧ dist Y O₄ = R ∧
      dist Z O₁ = R ∧ dist Z O₂ = R ∧ dist Z O₃ = R ∧ dist Z O₄ = R := by
  intro A B C D E F O₁ O₂ O₃ O₄ hE1 hE2 hF1 hF2 n1 n2 n3 n4 ⟨h1a, h1d⟩ ⟨h2b, h2c⟩ ⟨h3a, h3b⟩ ⟨h4c, h4d⟩
  obtain ⟨X1, X2, Y1, Y2, Z1, Z2, ρ, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ :=
    coords (A 0) (A 1) (B 0) (B 1) (C 0) (C 1) (D 0) (D 1) (E 0) (E 1) (F 0) (F 1)
      (O₁ 0) (O₁ 1) (O₂ 0) (O₂ 1) (O₃ 0) (O₃ 1) (O₄ 0) (O₄ 1)
      (t_line hE1) (t_line hE2) (t_line hF1) (t_line hF2) (t_ai n1) (t_ai n2) (t_ai n3) (t_ai n4)
      (t_sq h1a) (t_sq h1d) (t_sq h2b) (t_sq h2c) (t_sq h3a) (t_sq h3b) (t_sq h4c) (t_sq h4d)
  refine ⟨!₂[X1, X2], !₂[Y1, Y2], !₂[Z1, Z2], Real.sqrt ρ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [t_dist, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10]

end MO477

theorem OMA.solution : type_of% @OMA.S_mo_477497.main := MO477.top
