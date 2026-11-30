import OMAStatements.S_mo_393569
import Mathlib
-- Credit: @LordMike

namespace MO393

/-- the quadratic form e -/
def n_Q (e11 e12 e22 a b : ℝ) : ℝ := e11 * a ^ 2 + 2 * e12 * a * b + e22 * b ^ 2

/-- the bilinear form of e -/
def n_B (e11 e12 e22 a b c d : ℝ) : ℝ := e11 * a * c + e12 * (a * d + b * c) + e22 * b * d

theorem n_cs0 (e11 e12 e22 : ℝ) (hpsd : ∀ a b : ℝ, 0 ≤ n_Q e11 e12 e22 a b) :
    e12 ^ 2 ≤ e11 * e22 := by
  have h1 := hpsd 1 0
  have h2 := hpsd 0 1
  have h3 := hpsd e22 (-e12)
  have h4 := hpsd e12 (-e11)
  have h5 := hpsd 1 1
  have h6 := hpsd 1 (-1)
  unfold n_Q at h1 h2 h3 h4 h5 h6
  rcases lt_or_eq_of_le (show 0 ≤ e11 by linarith) with h | h
  · nlinarith
  · rcases lt_or_eq_of_le (show 0 ≤ e22 by linarith) with h' | h'
    · nlinarith
    · subst h
      subst h'
      nlinarith

theorem n_csB (e11 e12 e22 : ℝ) (hcs : e12 ^ 2 ≤ e11 * e22) (a b c d : ℝ) :
    n_B e11 e12 e22 a b c d ^ 2 ≤ n_Q e11 e12 e22 a b * n_Q e11 e12 e22 c d := by
  have hid : n_Q e11 e12 e22 a b * n_Q e11 e12 e22 c d - n_B e11 e12 e22 a b c d ^ 2
      = (e11 * e22 - e12 ^ 2) * (a * d - b * c) ^ 2 := by
    unfold n_Q n_B; ring
  have : 0 ≤ (e11 * e22 - e12 ^ 2) * (a * d - b * c) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

theorem n_Q_neg (e11 e12 e22 a b : ℝ) : n_Q e11 e12 e22 (-a) (-b) = n_Q e11 e12 e22 a b := by
  unfold n_Q; ring

theorem n_Q_mir (e11 e12 e22 a b : ℝ) : n_Q e11 (-e12) e22 a (-b) = n_Q e11 e12 e22 a b := by
  unfold n_Q; ring

theorem n_param (t1 t2 x1 x2 : ℝ) (ht : t1 ^ 2 + t2 ^ 2 = 1) (h : x1 * t1 + x2 * t2 = 1) :
    x1 = t1 - (t1 * x2 - t2 * x1) * t2 ∧ x2 = t2 + (t1 * x2 - t2 * x1) * t1 := by
  constructor
  · linear_combination t1 * h - x1 * ht
  · linear_combination t2 * h - x2 * ht

theorem n_quad (a b c s r : ℝ) (hsr : s ≠ r) (hs : c + 2 * b * s + a * s ^ 2 = 1)
    (hr : c + 2 * b * r + a * r ^ 2 = 1) : a * (s + r) + 2 * b = 0 := by
  have : (s - r) * (a * (s + r) + 2 * b) = 0 := by linear_combination hs - hr
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) hsr
  · exact h

theorem n_quad2 (a b c s r : ℝ) (ha : 0 ≤ a) (hc : c < 1) (hsr : s ≠ r)
    (hs : c + 2 * b * s + a * s ^ 2 = 1) (hr : c + 2 * b * r + a * r ^ 2 = 1) : s * r < 0 := by
  have h := n_quad a b c s r hsr hs hr
  have h2 : a * (s * r) = c - 1 := by linear_combination s * h - hs
  by_contra h'
  push Not at h'
  have := mul_nonneg ha h'
  linarith

theorem n_quad3 (a b c s r w : ℝ) (_ha : 0 ≤ a) (hc : c < 1) (hsr : s ≠ r) (hwr : w ≠ r)
    (hs : c + 2 * b * s + a * s ^ 2 = 1) (hr : c + 2 * b * r + a * r ^ 2 = 1)
    (hw : c + 2 * b * w + a * w ^ 2 = 1) : s = w := by
  have h1 := n_quad a b c s r hsr hs hr
  have h2 := n_quad a b c w r hwr hw hr
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0] at h1 hs
    have hb : b = 0 := by linarith
    rw [hb] at hs
    norm_num at hs
    linarith
  have h3 : a * (s - w) = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.1 h3 with h | h
  · exact absurd h ha0
  · exact sub_eq_zero.1 h

theorem n_roots (e11 e12 e22 : ℝ) (hpsd : ∀ a b : ℝ, 0 ≤ n_Q e11 e12 e22 a b)
    (t1 t2 s r : ℝ) (hlt : n_Q e11 e12 e22 t1 t2 < 1) (hsr : s ≠ r)
    (hs : n_Q e11 e12 e22 (t1 - s * t2) (t2 + s * t1) = 1)
    (hr : n_Q e11 e12 e22 (t1 - r * t2) (t2 + r * t1) = 1) : s * r < 0 :=
  n_quad2 (n_Q e11 e12 e22 (-t2) t1) (n_B e11 e12 e22 t1 t2 (-t2) t1) (n_Q e11 e12 e22 t1 t2)
    s r (hpsd _ _) hlt hsr (by unfold n_Q at hs; unfold n_Q n_B; linear_combination hs)
    (by unfold n_Q at hr; unfold n_Q n_B; linear_combination hr)

theorem n_third (e11 e12 e22 : ℝ) (hpsd : ∀ a b : ℝ, 0 ≤ n_Q e11 e12 e22 a b)
    (t1 t2 s r w : ℝ) (hlt : n_Q e11 e12 e22 t1 t2 < 1) (hsr : s ≠ r) (hwr : w ≠ r)
    (hs : n_Q e11 e12 e22 (t1 - s * t2) (t2 + s * t1) = 1)
    (hr : n_Q e11 e12 e22 (t1 - r * t2) (t2 + r * t1) = 1)
    (hw : n_Q e11 e12 e22 (t1 - w * t2) (t2 + w * t1) = 1) : s = w :=
  n_quad3 (n_Q e11 e12 e22 (-t2) t1) (n_B e11 e12 e22 t1 t2 (-t2) t1) (n_Q e11 e12 e22 t1 t2)
    s r w (hpsd _ _) hlt hsr hwr (by unfold n_Q at hs; unfold n_Q n_B; linear_combination hs)
    (by unfold n_Q at hr; unfold n_Q n_B; linear_combination hr)
    (by unfold n_Q at hw; unfold n_Q n_B; linear_combination hw)

theorem n_tan_unique (t1 t2 u1 u2 x1 x2 : ℝ) (ht : t1 ^ 2 + t2 ^ 2 = 1) (hu : u1 ^ 2 + u2 ^ 2 = 1)
    (h1 : x1 * t1 + x2 * t2 = 1) (h2 : x1 * u1 + x2 * u2 = 1)
    (hpos : 0 < (t1 * x2 - t2 * x1) * (u1 * x2 - u2 * x1)) :
    t1 = u1 ∧ t2 = u2 ∧ t1 * x2 - t2 * x1 = u1 * x2 - u2 * x1 := by
  obtain ⟨s, hsd⟩ : ∃ s, s = t1 * x2 - t2 * x1 := ⟨_, rfl⟩
  obtain ⟨r, hrd⟩ : ∃ r, r = u1 * x2 - u2 * x1 := ⟨_, rfl⟩
  rw [← hsd, ← hrd] at hpos ⊢
  have hNs : x1 ^ 2 + x2 ^ 2 = 1 + s ^ 2 := by
    rw [hsd]
    linear_combination (-(x1 ^ 2 + x2 ^ 2)) * ht + (x1 * t1 + x2 * t2 + 1) * h1
  have hNr : x1 ^ 2 + x2 ^ 2 = 1 + r ^ 2 := by
    rw [hrd]
    linear_combination (-(x1 ^ 2 + x2 ^ 2)) * hu + (x1 * u1 + x2 * u2 + 1) * h2
  have hsr : s = r := by
    have : (s - r) * (s + r) = 0 := by linear_combination hNr - hNs
    rcases mul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · have : r = -s := by linarith
      rw [this] at hpos
      nlinarith [sq_nonneg s]
  have hN : 0 < x1 ^ 2 + x2 ^ 2 := by rw [hNs]; positivity
  have ht1 : t1 * (x1 ^ 2 + x2 ^ 2) = x1 + s * x2 := by rw [hsd]; linear_combination x1 * h1
  have ht2 : t2 * (x1 ^ 2 + x2 ^ 2) = x2 - s * x1 := by rw [hsd]; linear_combination x2 * h1
  have hu1 : u1 * (x1 ^ 2 + x2 ^ 2) = x1 + r * x2 := by rw [hrd]; linear_combination x1 * h2
  have hu2 : u2 * (x1 ^ 2 + x2 ^ 2) = x2 - r * x1 := by rw [hrd]; linear_combination x2 * h2
  refine ⟨?_, ?_, hsr⟩
  · apply mul_right_cancel₀ hN.ne'
    rw [ht1, hu1, hsr]
  · apply mul_right_cancel₀ hN.ne'
    rw [ht2, hu2, hsr]

theorem n_Kcore (e11 e12 e22 : ℝ) (hcs : e12 ^ 2 ≤ e11 * e22) (t1 t2 x1 x2 α β : ℝ)
    (het : n_Q e11 e12 e22 t1 t2 ≤ 1) (_het0 : 0 ≤ n_Q e11 e12 e22 t1 t2)
    (hex : n_Q e11 e12 e22 x1 x2 = 1) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : α + β < 1) :
    n_Q e11 e12 e22 (-α * t1 - β * x1) (-α * t2 - β * x2) < 1 := by
  have hcsB := n_csB e11 e12 e22 hcs t1 t2 x1 x2
  rw [hex, mul_one] at hcsB
  have hB : n_B e11 e12 e22 t1 t2 x1 x2 ≤ 1 := by nlinarith
  have hid : n_Q e11 e12 e22 (-α * t1 - β * x1) (-α * t2 - β * x2)
      = α ^ 2 * n_Q e11 e12 e22 t1 t2 + 2 * (α * β) * n_B e11 e12 e22 t1 t2 x1 x2
        + β ^ 2 * n_Q e11 e12 e22 x1 x2 := by
    unfold n_Q n_B; ring
  rw [hid, hex]
  have h1 : α ^ 2 * n_Q e11 e12 e22 t1 t2 ≤ α ^ 2 := mul_le_of_le_one_right (sq_nonneg _) het
  have h2 : 2 * (α * β) * n_B e11 e12 e22 t1 t2 x1 x2 ≤ 2 * (α * β) :=
    mul_le_of_le_one_right (by positivity) hB
  have h3 : α ^ 2 + 2 * (α * β) + β ^ 2 < 1 := by nlinarith
  linarith

theorem n_K0 (e11 e12 e22 : ℝ) (hcs : e12 ^ 2 ≤ e11 * e22)
    (t1 t2 u1 u2 s r : ℝ) (ht : t1 ^ 2 + t2 ^ 2 = 1) (hu : u1 ^ 2 + u2 ^ 2 = 1)
    (hσ : 0 < t1 * u2 - t2 * u1) (hc : t1 * u1 + t2 * u2 ≤ 0) (hs : s < 0) (hr : r < 0)
    (het : n_Q e11 e12 e22 t1 t2 ≤ 1) (het0 : 0 ≤ n_Q e11 e12 e22 t1 t2)
    (hex : n_Q e11 e12 e22 (t1 - s * t2) (t2 + s * t1) = 1)
    (hey : n_Q e11 e12 e22 (u1 - r * u2) (u2 + r * u1) = 1) :
    0 < (t1 - s * t2) * (u2 + r * u1) - (t2 + s * t1) * (u1 - r * u2) := by
  by_contra hD
  push Not at hD
  obtain ⟨D, hDd⟩ : ∃ D, D = (t1 - s * t2) * (u2 + r * u1) - (t2 + s * t1) * (u1 - r * u2) :=
    ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d, d = t1 * (u2 + r * u1) - t2 * (u1 - r * u2) := ⟨_, rfl⟩
  have hs0 : s ≠ 0 := hs.ne
  obtain ⟨α, hα⟩ : ∃ α, α = D / s := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = -d / s := ⟨_, rfl⟩
  have hαs : α * s = D := by rw [hα]; field_simp
  have hβs : β * s = -d := by rw [hβ]; field_simp
  have hE1 : s * (u1 - r * u2) = -D * t1 + d * (t1 - s * t2) := by
    rw [hDd, hdd]; linear_combination (-(s * (u1 - r * u2))) * ht
  have hE2 : s * (u2 + r * u1) = -D * t2 + d * (t2 + s * t1) := by
    rw [hDd, hdd]; linear_combination (-(s * (u2 + r * u1))) * ht
  have hy1 : u1 - r * u2 = -α * t1 - β * (t1 - s * t2) := by
    apply mul_left_cancel₀ hs0
    linear_combination hE1 + t1 * hαs + (t1 - s * t2) * hβs
  have hy2 : u2 + r * u1 = -α * t2 - β * (t2 + s * t1) := by
    apply mul_left_cancel₀ hs0
    linear_combination hE2 + t2 * hαs + (t2 + s * t1) * hβs
  have hd : 0 < d := by
    have e : d = (t1 * u2 - t2 * u1) + r * (t1 * u1 + t2 * u2) := by rw [hdd]; ring
    have := mul_nonneg_of_nonpos_of_nonpos hr.le hc
    linarith
  have hα0 : 0 ≤ α := by rw [hα]; exact div_nonneg_of_nonpos (by linarith) hs.le
  have hβ0 : 0 ≤ β := by rw [hβ]; exact div_nonneg_of_nonpos (by linarith) hs.le
  have hab' : (α + β) * s = (r * (t1 * u2 - t2 * u1) - (t1 * u1 + t2 * u2)) * s := by
    linear_combination hαs + hβs + hDd - hdd
  have hab'' := mul_right_cancel₀ hs0 hab'
  have hrσ : r * (t1 * u2 - t2 * u1) < 0 := mul_neg_of_neg_of_pos hr hσ
  have hcm : -1 ≤ t1 * u1 + t2 * u2 := by
    have e : (t1 + u1) ^ 2 + (t2 + u2) ^ 2 = 2 + 2 * (t1 * u1 + t2 * u2) := by
      linear_combination ht + hu
    linarith [sq_nonneg (t1 + u1), sq_nonneg (t2 + u2)]
  have hab : α + β < 1 := by linarith
  have := n_Kcore e11 e12 e22 hcs t1 t2 (t1 - s * t2) (t2 + s * t1) α β het het0 hex hα0 hβ0 hab
  rw [← hy1, ← hy2] at this
  linarith

theorem n_K (e11 e12 e22 : ℝ) (hcs : e12 ^ 2 ≤ e11 * e22)
    (t1 t2 u1 u2 s r : ℝ) (ht : t1 ^ 2 + t2 ^ 2 = 1) (hu : u1 ^ 2 + u2 ^ 2 = 1)
    (hσ : 0 < t1 * u2 - t2 * u1) (hs : s < 0) (hr : r < 0)
    (het : n_Q e11 e12 e22 t1 t2 ≤ 1) (het0 : 0 ≤ n_Q e11 e12 e22 t1 t2)
    (heu : n_Q e11 e12 e22 u1 u2 ≤ 1) (heu0 : 0 ≤ n_Q e11 e12 e22 u1 u2)
    (hex : n_Q e11 e12 e22 (t1 - s * t2) (t2 + s * t1) = 1)
    (hey : n_Q e11 e12 e22 (u1 - r * u2) (u2 + r * u1) = 1) :
    0 < (t1 - s * t2) * (u2 + r * u1) - (t2 + s * t1) * (u1 - r * u2) := by
  by_cases hc : t1 * u1 + t2 * u2 ≤ 0
  · exact n_K0 e11 e12 e22 hcs t1 t2 u1 u2 s r ht hu hσ hc hs hr het het0 hex hey
  · push Not at hc
    have h := n_K0 e11 e12 e22 hcs u1 u2 (-t1) (-t2) r s hu (by linear_combination ht)
      (by linarith [show u1 * -t2 - u2 * -t1 = t1 * u2 - t2 * u1 by ring])
      (by linarith [show u1 * -t1 + u2 * -t2 = -(t1 * u1 + t2 * u2) by ring]) hr hs heu heu0 hey
      (by unfold n_Q at hex ⊢; linear_combination hex)
    linarith [show (u1 - r * u2) * (-t2 + s * -t1) - (u2 + r * u1) * (-t1 - s * -t2)
      = (t1 - s * t2) * (u2 + r * u1) - (t2 + s * t1) * (u1 - r * u2) by ring]

theorem n_K' (e11 e12 e22 : ℝ) (hpsd : ∀ a b : ℝ, 0 ≤ n_Q e11 e12 e22 a b)
    (t1 t2 u1 u2 s r : ℝ) (ht : t1 ^ 2 + t2 ^ 2 = 1) (hu : u1 ^ 2 + u2 ^ 2 = 1)
    (hσ : 0 < t1 * u2 - t2 * u1) (hs : 0 < s) (hr : 0 < r)
    (het : n_Q e11 e12 e22 t1 t2 ≤ 1) (heu : n_Q e11 e12 e22 u1 u2 ≤ 1)
    (hex : n_Q e11 e12 e22 (t1 - s * t2) (t2 + s * t1) = 1)
    (hey : n_Q e11 e12 e22 (u1 - r * u2) (u2 + r * u1) = 1) :
    0 < (t1 - s * t2) * (u2 + r * u1) - (t2 + s * t1) * (u1 - r * u2) := by
  have hcs := n_cs0 e11 e12 e22 hpsd
  have h := n_K e11 (-e12) e22 (by rw [neg_sq]; exact hcs) u1 (-u2) t1 (-t2) (-r) (-s)
    (by linear_combination hu) (by linear_combination ht)
    (by linarith [show u1 * -t2 - -u2 * t1 = t1 * u2 - t2 * u1 by ring]) (by linarith)
    (by linarith) (by rw [n_Q_mir]; exact heu) (by rw [n_Q_mir]; exact hpsd _ _)
    (by rw [n_Q_mir]; exact het) (by rw [n_Q_mir]; exact hpsd _ _)
    (by unfold n_Q at hey ⊢; linear_combination hey)
    (by unfold n_Q at hex ⊢; linear_combination hex)
  linarith [show (u1 - -r * -u2) * (-t2 + -s * t1) - (-u2 + -r * u1) * (t1 - -s * -t2)
    = (t1 - s * t2) * (u2 + r * u1) - (t2 + s * t1) * (u1 - r * u2) by ring]

theorem n_step (e11 e12 e22 : ℝ) (hpsd : ∀ a b : ℝ, 0 ≤ n_Q e11 e12 e22 a b)
    (t1 t2 u1 u2 s s' r r' a1 a2 b1 b2 c1 c2 d1 d2 : ℝ)
    (ht : t1 ^ 2 + t2 ^ 2 = 1) (hu : u1 ^ 2 + u2 ^ 2 = 1)
    (hs : s < 0) (hs' : 0 < s') (hr : r < 0) (hr' : 0 < r')
    (het : n_Q e11 e12 e22 t1 t2 < 1) (heu : n_Q e11 e12 e22 u1 u2 < 1)
    (ha1 : a1 = t1 - s * t2) (ha2 : a2 = t2 + s * t1)
    (hb1 : b1 = t1 - s' * t2) (hb2 : b2 = t2 + s' * t1)
    (hc1 : c1 = u1 - r * u2) (hc2 : c2 = u2 + r * u1)
    (hd1 : d1 = u1 - r' * u2) (hd2 : d2 = u2 + r' * u1)
    (hx : n_Q e11 e12 e22 a1 a2 = 1) (hx' : n_Q e11 e12 e22 b1 b2 = 1)
    (hy : n_Q e11 e12 e22 c1 c2 = 1) (hy' : n_Q e11 e12 e22 d1 d2 = 1)
    (hD : 0 < a1 * c2 - a2 * c1) : 0 < b1 * d2 - b2 * d1 := by
  subst ha1 ha2 hb1 hb2 hc1 hc2 hd1 hd2
  have hcs := n_cs0 e11 e12 e22 hpsd
  rcases lt_trichotomy (t1 * u2 - t2 * u1) 0 with hσ | hσ | hσ
  · have h := n_K e11 e12 e22 hcs u1 u2 t1 t2 r s hu ht (by linarith) hr hs heu.le (hpsd _ _)
      het.le (hpsd _ _) hy hx
    linarith [show (u1 - r * u2) * (t2 + s * t1) - (u2 + r * u1) * (t1 - s * t2)
      = -((t1 - s * t2) * (u2 + r * u1) - (t2 + s * t1) * (u1 - r * u2)) by ring]
  · exfalso
    have hc2 : (t1 * u1 + t2 * u2) ^ 2 = 1 := by
      linear_combination (u1 ^ 2 + u2 ^ 2) * ht + hu - (t1 * u2 - t2 * u1) * hσ
    have hcc : (t1 * u1 + t2 * u2 - 1) * (t1 * u1 + t2 * u2 + 1) = 0 := by
      linear_combination hc2
    rcases mul_eq_zero.1 hcc with hc | hc
    · have h0 : (t1 - u1) ^ 2 + (t2 - u2) ^ 2 = 0 := by linear_combination ht + hu - 2 * hc
      have a1 : (t1 - u1) ^ 2 = 0 := by linarith [sq_nonneg (t1 - u1), sq_nonneg (t2 - u2)]
      have a2 : (t2 - u2) ^ 2 = 0 := by linarith [sq_nonneg (t1 - u1), sq_nonneg (t2 - u2)]
      have e1 : u1 = t1 := (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 a1)).symm
      have e2 : u2 = t2 := (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 a2)).symm
      subst e1 e2
      have hrs : r = s := by
        by_contra hne
        have := n_roots e11 e12 e22 hpsd u1 u2 r s het hne hy hx
        linarith [mul_pos_of_neg_of_neg hr hs]
      subst hrs
      linarith [show (u1 - r * u2) * (u2 + r * u1) - (u2 + r * u1) * (u1 - r * u2) = 0 by ring]
    · have h0 : (t1 + u1) ^ 2 + (t2 + u2) ^ 2 = 0 := by linear_combination ht + hu + 2 * hc
      have a1 : (t1 + u1) ^ 2 = 0 := by linarith [sq_nonneg (t1 + u1), sq_nonneg (t2 + u2)]
      have a2 : (t2 + u2) ^ 2 = 0 := by linarith [sq_nonneg (t1 + u1), sq_nonneg (t2 + u2)]
      have e1 : u1 = -t1 := by linarith [pow_eq_zero_iff two_ne_zero |>.1 a1]
      have e2 : u2 = -t2 := by linarith [pow_eq_zero_iff two_ne_zero |>.1 a2]
      subst e1 e2
      have hy2 : n_Q e11 e12 e22 (t1 - r * t2) (t2 + r * t1) = 1 := by
        unfold n_Q at hy ⊢; linear_combination hy
      have hrs : r = s := by
        by_contra hne
        have := n_roots e11 e12 e22 hpsd t1 t2 r s het hne hy2 hx
        linarith [mul_pos_of_neg_of_neg hr hs]
      subst hrs
      linarith [show (t1 - r * t2) * (-t2 + r * -t1) - (t2 + r * t1) * (-t1 - r * -t2) = 0 by ring]
  · exact n_K' e11 e12 e22 hpsd t1 t2 u1 u2 s' r' ht hu hσ hs' hr' het.le heu.le hx' hy'

theorem n_pm (e11 e12 e22 x1 x2 y1 y2 : ℝ) (hdet : x1 * y2 - x2 * y1 = 0)
    (hx : n_Q e11 e12 e22 x1 x2 = 1) (hy : n_Q e11 e12 e22 y1 y2 = 1) :
    (y1 = x1 ∧ y2 = x2) ∨ (y1 = -x1 ∧ y2 = -x2) := by
  have hN : 0 < x1 ^ 2 + x2 ^ 2 := by
    by_contra h
    have a1 : x1 ^ 2 = 0 := by linarith [sq_nonneg x1, sq_nonneg x2]
    have a2 : x2 ^ 2 = 0 := by linarith [sq_nonneg x1, sq_nonneg x2]
    have e1 := pow_eq_zero_iff two_ne_zero |>.1 a1
    have e2 := pow_eq_zero_iff two_ne_zero |>.1 a2
    rw [e1, e2] at hx
    unfold n_Q at hx
    norm_num at hx
  obtain ⟨l, hl⟩ : ∃ l, l = (x1 * y1 + x2 * y2) / (x1 ^ 2 + x2 ^ 2) := ⟨_, rfl⟩
  have hl' : l * (x1 ^ 2 + x2 ^ 2) = x1 * y1 + x2 * y2 := by rw [hl]; field_simp
  have hy1 : y1 = l * x1 := by
    apply mul_right_cancel₀ hN.ne'
    linear_combination (-x2) * hdet - x1 * hl'
  have hy2 : y2 = l * x2 := by
    apply mul_right_cancel₀ hN.ne'
    linear_combination x1 * hdet - x2 * hl'
  rw [hy1, hy2] at hy ⊢
  have hl2 : l ^ 2 = 1 := by
    have e : n_Q e11 e12 e22 (l * x1) (l * x2) = l ^ 2 * n_Q e11 e12 e22 x1 x2 := by
      unfold n_Q; ring
    rw [e, hx] at hy
    linarith
  have : (l - 1) * (l + 1) = 0 := by linear_combination hl2
  rcases mul_eq_zero.1 this with h | h
  · left
    have : l = 1 := by linarith
    subst this
    constructor <;> ring
  · right
    have : l = -1 := by linarith
    subst this
    constructor <;> ring

theorem n_corePos (e11 e12 e22 : ℝ)
    (hE : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → n_Q e11 e12 e22 a b < 1)
    (hpsd : ∀ a b : ℝ, 0 ≤ n_Q e11 e12 e22 a b)
    (t1 t2 x1 x2 : ZMod 8 → ℝ)
    (ht : ∀ i, t1 i ^ 2 + t2 i ^ 2 = 1)
    (hx : ∀ i, n_Q e11 e12 e22 (x1 i) (x2 i) = 1)
    (h1 : ∀ i, x1 i * t1 i + x2 i * t2 i = 1)
    (h2 : ∀ i, x1 (i + 1) * t1 i + x2 (i + 1) * t2 i = 1)
    (hinj : ∀ i j, x1 i = x1 j → x2 i = x2 j → i = j)
    (hpos : ∀ i, 0 < t1 i * x2 (i + 1) - t2 i * x1 (i + 1)) :
    ∀ i, x1 (i + 4) = -x1 i ∧ x2 (i + 4) = -x2 i := by
  obtain ⟨s, hsd⟩ : ∃ s : ZMod 8 → ℝ, ∀ i, s i = t1 i * x2 i - t2 i * x1 i :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨s', hsd'⟩ : ∃ s : ZMod 8 → ℝ, ∀ i, s i = t1 i * x2 (i + 1) - t2 i * x1 (i + 1) :=
    ⟨_, fun _ => rfl⟩
  have hp : ∀ i, x1 i = t1 i - s i * t2 i ∧ x2 i = t2 i + s i * t1 i := fun i => by
    rw [hsd]; exact n_param _ _ _ _ (ht i) (h1 i)
  have hp' : ∀ i, x1 (i + 1) = t1 i - s' i * t2 i ∧ x2 (i + 1) = t2 i + s' i * t1 i :=
    fun i => by rw [hsd']; exact n_param _ _ _ _ (ht i) (h2 i)
  have hs'pos : ∀ i, 0 < s' i := fun i => by rw [hsd']; exact hpos i
  have hsneg : ∀ i, s i < 0 := by
    intro i
    have hne : s i ≠ s' i := by
      intro h
      have := hinj i (i + 1) (by rw [(hp i).1, (hp' i).1, h]) (by rw [(hp i).2, (hp' i).2, h])
      have h10 : (1 : ZMod 8) = 0 := by linear_combination -this
      exact absurd h10 (by decide)
    have hq1 := hx i
    rw [(hp i).1, (hp i).2] at hq1
    have hq2 := hx (i + 1)
    rw [(hp' i).1, (hp' i).2] at hq2
    have := n_roots e11 e12 e22 hpsd (t1 i) (t2 i) (s i) (s' i) (hE _ _ (ht i)) hne hq1 hq2
    by_contra h
    push Not at h
    have := mul_nonneg h (hs'pos i).le
    linarith
  have step : ∀ i j, 0 < x1 i * x2 j - x2 i * x1 j →
      0 < x1 (i + 1) * x2 (j + 1) - x2 (i + 1) * x1 (j + 1) := by
    intro i j hij
    exact n_step e11 e12 e22 hpsd (t1 i) (t2 i) (t1 j) (t2 j) (s i) (s' i) (s j) (s' j)
      (x1 i) (x2 i) (x1 (i + 1)) (x2 (i + 1)) (x1 j) (x2 j) (x1 (j + 1)) (x2 (j + 1))
      (ht i) (ht j) (hsneg i) (hs'pos i) (hsneg j) (hs'pos j) (hE _ _ (ht i)) (hE _ _ (ht j))
      (hp i).1 (hp i).2 (hp' i).1 (hp' i).2 (hp j).1 (hp j).2 (hp' j).1 (hp' j).2
      (hx i) (hx (i + 1)) (hx j) (hx (j + 1)) hij
  have step4 : ∀ i j, 0 < x1 i * x2 j - x2 i * x1 j →
      0 < x1 (i + 4) * x2 (j + 4) - x2 (i + 4) * x1 (j + 4) := by
    intro i j hij
    have := step _ _ (step _ _ (step _ _ (step _ _ hij)))
    rwa [show i + 1 + 1 + 1 + 1 = i + 4 by ring, show j + 1 + 1 + 1 + 1 = j + 4 by ring] at this
  have h8 : (8 : ZMod 8) = 0 := by decide
  intro i
  have hii : i + 4 + 4 = i := by linear_combination h8
  rcases lt_trichotomy (x1 i * x2 (i + 4) - x2 i * x1 (i + 4)) 0 with hD | hD | hD
  · exfalso
    have := step4 (i + 4) i (by linarith)
    rw [hii] at this
    linarith
  · rcases n_pm e11 e12 e22 (x1 i) (x2 i) (x1 (i + 4)) (x2 (i + 4)) hD (hx i) (hx (i + 4)) with
      h | h
    · exfalso
      have := hinj _ _ h.1 h.2
      have h4 : (4 : ZMod 8) = 0 := by linear_combination this
      exact absurd h4 (by decide)
    · exact h
  · exfalso
    have := step4 i (i + 4) hD
    rw [hii] at this
    linarith

theorem coreN (e11 e12 e22 : ℝ)
    (hE : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → e11 * a ^ 2 + 2 * e12 * a * b + e22 * b ^ 2 < 1)
    (hpsd : ∀ a b : ℝ, 0 ≤ e11 * a ^ 2 + 2 * e12 * a * b + e22 * b ^ 2)
    (t1 t2 x1 x2 : ZMod 8 → ℝ)
    (ht : ∀ i, t1 i ^ 2 + t2 i ^ 2 = 1)
    (hx : ∀ i, e11 * x1 i ^ 2 + 2 * e12 * x1 i * x2 i + e22 * x2 i ^ 2 = 1)
    (h1 : ∀ i, x1 i * t1 i + x2 i * t2 i = 1)
    (h2 : ∀ i, x1 (i + 1) * t1 i + x2 (i + 1) * t2 i = 1)
    (hinj : ∀ i j, x1 i = x1 j → x2 i = x2 j → i = j) :
    ∀ i, x1 (i + 4) = -x1 i ∧ x2 (i + 4) = -x2 i := by
  have hE' : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → n_Q e11 e12 e22 a b < 1 := hE
  have hpsd' : ∀ a b : ℝ, 0 ≤ n_Q e11 e12 e22 a b := hpsd
  have hx' : ∀ i, n_Q e11 e12 e22 (x1 i) (x2 i) = 1 := hx
  obtain ⟨s, hsd⟩ : ∃ s : ZMod 8 → ℝ, ∀ i, s i = t1 i * x2 i - t2 i * x1 i :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨s', hsd'⟩ : ∃ s : ZMod 8 → ℝ, ∀ i, s i = t1 i * x2 (i + 1) - t2 i * x1 (i + 1) :=
    ⟨_, fun _ => rfl⟩
  have hp : ∀ i, x1 i = t1 i - s i * t2 i ∧ x2 i = t2 i + s i * t1 i := fun i => by
    rw [hsd]; exact n_param _ _ _ _ (ht i) (h1 i)
  have hp' : ∀ i, x1 (i + 1) = t1 i - s' i * t2 i ∧ x2 (i + 1) = t2 i + s' i * t1 i :=
    fun i => by rw [hsd']; exact n_param _ _ _ _ (ht i) (h2 i)
  have hq : ∀ i, n_Q e11 e12 e22 (t1 i - s i * t2 i) (t2 i + s i * t1 i) = 1 := fun i => by
    have := hx' i; rwa [(hp i).1, (hp i).2] at this
  have hq' : ∀ i, n_Q e11 e12 e22 (t1 i - s' i * t2 i) (t2 i + s' i * t1 i) = 1 := fun i => by
    have := hx' (i + 1); rwa [(hp' i).1, (hp' i).2] at this
  have hne : ∀ i, s i ≠ s' i := by
    intro i h
    have := hinj i (i + 1) (by rw [(hp i).1, (hp' i).1, h]) (by rw [(hp i).2, (hp' i).2, h])
    have h10 : (1 : ZMod 8) = 0 := by linear_combination -this
    exact absurd h10 (by decide)
  have hss' : ∀ i, s i * s' i < 0 := fun i =>
    n_roots e11 e12 e22 hpsd' (t1 i) (t2 i) (s i) (s' i) (hE' _ _ (ht i)) (hne i) (hq i) (hq' i)
  have hsne : ∀ i, s i ≠ 0 := fun i h => by
    have := hss' i; rw [h, zero_mul] at this; exact lt_irrefl _ this
  have hs'ne : ∀ i, s' i ≠ 0 := fun i h => by
    have := hss' i; rw [h, mul_zero] at this; exact lt_irrefl _ this
  have hcons : ∀ i, s' i * s (i + 1) < 0 := by
    intro i
    by_contra hc
    push Not at hc
    have hpos : 0 < s' i * s (i + 1) :=
      lt_of_le_of_ne hc (mul_ne_zero (hs'ne i) (hsne (i + 1))).symm
    rw [hsd', hsd] at hpos
    obtain ⟨e1, e2, e3⟩ := n_tan_unique (t1 i) (t2 i) (t1 (i + 1)) (t2 (i + 1)) (x1 (i + 1))
      (x2 (i + 1)) (ht i) (ht (i + 1)) (h2 i) (h1 (i + 1)) hpos
    have e3' : s' i = s (i + 1) := by rw [hsd', hsd]; exact e3
    have hw : n_Q e11 e12 e22 (t1 i - s' (i + 1) * t2 i) (t2 i + s' (i + 1) * t1 i) = 1 := by
      have := hq' (i + 1); rwa [← e1, ← e2] at this
    have hwr : s' (i + 1) ≠ s' i := by
      intro h
      have := hss' (i + 1)
      rw [h, ← e3'] at this
      linarith [mul_self_nonneg (s' i)]
    have hsw := n_third e11 e12 e22 hpsd' (t1 i) (t2 i) (s i) (s' i) (s' (i + 1))
      (hE' _ _ (ht i)) (hne i) hwr (hq i) (hq' i) hw
    have := hinj i (i + 1 + 1) (by rw [(hp i).1, (hp' (i + 1)).1, ← e1, ← e2, hsw])
      (by rw [(hp i).2, (hp' (i + 1)).2, ← e1, ← e2, hsw])
    have h20 : (2 : ZMod 8) = 0 := by linear_combination -this
    exact absurd h20 (by decide)
  have hposprop : ∀ i, 0 < s' i → 0 < s' (i + 1) := by
    intro i h
    have a := hcons i
    have b := hss' (i + 1)
    have c : s (i + 1) < 0 := by
      by_contra hc; push Not at hc; have := mul_nonneg h.le hc; linarith
    by_contra hd; push Not at hd
    have := mul_nonneg_of_nonpos_of_nonpos c.le hd; linarith
  have hnegprop : ∀ i, s' i < 0 → s' (i + 1) < 0 := by
    intro i h
    have a := hcons i
    have b := hss' (i + 1)
    have c : 0 < s (i + 1) := by
      by_contra hc; push Not at hc; have := mul_nonneg_of_nonpos_of_nonpos h.le hc; linarith
    by_contra hd; push Not at hd
    have := mul_nonneg c.le hd; linarith
  have hnat : ∀ (P : ZMod 8 → Prop), P 0 → (∀ i, P i → P (i + 1)) → ∀ i, P i := by
    intro P h0 hst i
    have : ∀ n : ℕ, P (n : ZMod 8) := by
      intro n
      induction n with
      | zero => simpa using h0
      | succ n ih => push_cast; exact hst _ ih
    have := this i.val
    rwa [ZMod.natCast_zmod_val] at this
  have h8 : (8 : ZMod 8) = 0 := by decide
  rcases lt_or_gt_of_ne (hs'ne 0) with h0 | h0
  · have hneg := hnat _ h0 hnegprop
    have hspos : ∀ i, 0 < s i := fun i => by
      have := hss' i
      by_contra h
      push Not at h
      have := mul_nonneg_of_nonpos_of_nonpos h (hneg i).le
      linarith
    have h1' : ∀ i, x1 (-i) * t1 (-i - 1) + x2 (-i) * t2 (-i - 1) = 1 := fun i => by
      have := h2 (-i - 1); rwa [show -i - 1 + 1 = -i by ring] at this
    have h2' : ∀ i, x1 (-(i + 1)) * t1 (-i - 1) + x2 (-(i + 1)) * t2 (-i - 1) = 1 := fun i => by
      rw [show -(i + 1) = -i - 1 by ring]; exact h1 _
    have hinj' : ∀ i j, x1 (-i) = x1 (-j) → x2 (-i) = x2 (-j) → i = j := fun i j a b =>
      neg_inj.mp (hinj _ _ a b)
    have hpos' : ∀ i, 0 < t1 (-i - 1) * x2 (-(i + 1)) - t2 (-i - 1) * x1 (-(i + 1)) :=
      fun i => by
        have := hspos (-i - 1)
        rw [hsd] at this
        rwa [show -(i + 1) = -i - 1 by ring]
    have R := n_corePos e11 e12 e22 hE' hpsd' (fun i => t1 (-i - 1)) (fun i => t2 (-i - 1))
      (fun i => x1 (-i)) (fun i => x2 (-i)) (fun i => ht _) (fun i => hx' _) h1' h2' hinj' hpos'
    intro i
    have := R (-i)
    rwa [show -(-i + 4) = i + 4 by linear_combination -h8, neg_neg] at this
  · have hall := hnat _ h0 hposprop
    exact n_corePos e11 e12 e22 hE' hpsd' t1 t2 x1 x2 ht hx' h1 h2 hinj
      (fun i => by have := hall i; rwa [hsd'] at this)



/-! Part A: the common pole. -/

lemma p_quad_le {A B δ : ℝ} (hδ : 0 < δ) (h : ∀ ε : ℝ, |ε| ≤ δ → 0 ≤ ε * B + ε ^ 2 * A) :
    B ≤ 0 := by
  by_contra hB
  push Not at hB
  have hA : 0 ≤ |A| := abs_nonneg A
  have ht0 : 0 < min δ (B / (|A| + 1)) := lt_min hδ (div_pos hB (by linarith))
  have ht1 : min δ (B / (|A| + 1)) ≤ δ := min_le_left _ _
  have ht2 : min δ (B / (|A| + 1)) * (|A| + 1) ≤ B := by
    have := min_le_right δ (B / (|A| + 1))
    rwa [le_div_iff₀ (by linarith)] at this
  set t := min δ (B / (|A| + 1))
  have h1 := h (-t) (by rw [abs_neg, abs_of_pos ht0]; exact ht1)
  have h2 : A ≤ |A| := le_abs_self A
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg t), mul_le_mul_of_nonneg_left ht2 ht0.le]

lemma p_quad_eq {A B δ : ℝ} (hδ : 0 < δ) (h : ∀ ε : ℝ, |ε| ≤ δ → 0 ≤ ε * B + ε ^ 2 * A) :
    B = 0 := by
  have h1 := p_quad_le hδ h
  have h2 : -B ≤ 0 := p_quad_le (A := A) hδ (fun ε hε => by
    have := h (-ε) (by rwa [abs_neg])
    linarith [this, show (-ε) * B + (-ε) ^ 2 * A = ε * (-B) + ε ^ 2 * A by ring])
  linarith

lemma p_disc (o1 o2 ε : ℝ) (h : o1 ^ 2 + o2 ^ 2 < 1) (hε : |ε| ≤ (1 - (o1 ^ 2 + o2 ^ 2)) / 4) :
    (o1 + ε) ^ 2 + o2 ^ 2 ≤ 1 ∧ o1 ^ 2 + (o2 + ε) ^ 2 ≤ 1 := by
  have ha1 : |o1| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg o2], by nlinarith [sq_nonneg o2]⟩
  have ha2 : |o2| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg o1], by nlinarith [sq_nonneg o1]⟩
  have hm1 : ε * o1 ≤ |ε| * |o1| := by rw [← abs_mul]; exact le_abs_self _
  have hm2 : ε * o2 ≤ |ε| * |o2| := by rw [← abs_mul]; exact le_abs_self _
  have he0 : 0 ≤ |ε| := abs_nonneg ε
  have hsq : ε ^ 2 = |ε| ^ 2 := (sq_abs ε).symm
  have hq1 : |ε| * |o1| ≤ |ε| := mul_le_of_le_one_right he0 ha1
  have hq2 : |ε| * |o2| ≤ |ε| := mul_le_of_le_one_right he0 ha2
  have hO0 : 0 ≤ o1 ^ 2 + o2 ^ 2 := by positivity
  have hee : |ε| ^ 2 ≤ |ε| := by nlinarith
  constructor <;> nlinarith

lemma p_pole_core (n11 n12 n21 n22 m1 m2 : ℝ)
    (hin : ∀ p1 p2 : ℝ, p1 ^ 2 + p2 ^ 2 ≤ 1 →
      (n11 * p1 + n12 * p2 + m1) ^ 2 + (n21 * p1 + n22 * p2 + m2) ^ 2 < 1)
    (o1 o2 ρ0 : ℝ) (hO : o1 ^ 2 + o2 ^ 2 ≤ 1) (hneg : ρ0 < 0)
    (hzero : o1 ^ 2 + o2 ^ 2 - 1 =
      ρ0 * (1 - (n11 * o1 + n12 * o2 + m1) ^ 2 - (n21 * o1 + n22 * o2 + m2) ^ 2))
    (hge : ∀ p1 p2 : ℝ, p1 ^ 2 + p2 ^ 2 ≤ 1 →
      ρ0 * (1 - (n11 * p1 + n12 * p2 + m1) ^ 2 - (n21 * p1 + n22 * p2 + m2) ^ 2) ≤
        p1 ^ 2 + p2 ^ 2 - 1) :
    ∃ o1 o2 κ : ℝ, o1 ^ 2 + o2 ^ 2 < 1 ∧ 0 < κ ∧
      (n11 * o1 + n12 * o2 + m1) ^ 2 + (n21 * o1 + n22 * o2 + m2) ^ 2 - 1 =
        κ * (o1 ^ 2 + o2 ^ 2 - 1) ∧
      (n11 * o1 + n12 * o2 + m1) * n11 + (n21 * o1 + n22 * o2 + m2) * n21 = κ * o1 ∧
      (n11 * o1 + n12 * o2 + m1) * n12 + (n21 * o1 + n22 * o2 + m2) * n22 = κ * o2 := by
  have hfO := hin o1 o2 hO
  have hO' : o1 ^ 2 + o2 ^ 2 < 1 := by
    have := mul_neg_of_neg_of_pos hneg (show 0 < 1 - (n11 * o1 + n12 * o2 + m1) ^ 2 -
      (n21 * o1 + n22 * o2 + m2) ^ 2 by linarith)
    linarith
  have hδ : 0 < (1 - (o1 ^ 2 + o2 ^ 2)) / 4 := by linarith
  have hB1 : 2 * o1 + 2 * ρ0 * ((n11 * o1 + n12 * o2 + m1) * n11 +
      (n21 * o1 + n22 * o2 + m2) * n21) = 0 :=
    p_quad_eq (A := 1 + ρ0 * (n11 ^ 2 + n21 ^ 2)) hδ (fun ε hε => by
      have := hge (o1 + ε) o2 (p_disc o1 o2 ε hO' hε).1
      nlinarith [this, hzero])
  have hB2 : 2 * o2 + 2 * ρ0 * ((n11 * o1 + n12 * o2 + m1) * n12 +
      (n21 * o1 + n22 * o2 + m2) * n22) = 0 :=
    p_quad_eq (A := 1 + ρ0 * (n12 ^ 2 + n22 ^ 2)) hδ (fun ε hε => by
      have := hge o1 (o2 + ε) (p_disc o1 o2 ε hO' hε).2
      nlinarith [this, hzero])
  have hne : ρ0 ≠ 0 := hneg.ne
  refine ⟨o1, o2, -1 / ρ0, hO', ?_, ?_, ?_, ?_⟩
  · rw [neg_div]; exact neg_pos.mpr (div_neg_of_pos_of_neg one_pos hneg)
  · rw [hzero]; field_simp; ring
  · field_simp; linarith
  · field_simp; linarith

lemma p_min (n11 n12 n21 n22 m1 m2 : ℝ)
    (hin : ∀ p1 p2 : ℝ, p1 ^ 2 + p2 ^ 2 ≤ 1 →
      (n11 * p1 + n12 * p2 + m1) ^ 2 + (n21 * p1 + n22 * p2 + m2) ^ 2 < 1) :
    ∃ o1 o2 ρ0 : ℝ, o1 ^ 2 + o2 ^ 2 ≤ 1 ∧ ρ0 < 0 ∧
      o1 ^ 2 + o2 ^ 2 - 1 =
        ρ0 * (1 - (n11 * o1 + n12 * o2 + m1) ^ 2 - (n21 * o1 + n22 * o2 + m2) ^ 2) ∧
      ∀ p1 p2 : ℝ, p1 ^ 2 + p2 ^ 2 ≤ 1 →
        ρ0 * (1 - (n11 * p1 + n12 * p2 + m1) ^ 2 - (n21 * p1 + n22 * p2 + m2) ^ 2) ≤
          p1 ^ 2 + p2 ^ 2 - 1 := by
  let K : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}
  have hKc : IsCompact K := by
    apply (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)).of_isClosed_subset
    · exact isClosed_le (by fun_prop) continuous_const
    · intro p hp
      have hp' : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp
      refine Set.mem_prod.mpr ⟨Set.mem_Icc.mpr ⟨?_, ?_⟩, Set.mem_Icc.mpr ⟨?_, ?_⟩⟩ <;>
        nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  have hf : ∀ p ∈ K, 0 < 1 - (n11 * p.1 + n12 * p.2 + m1) ^ 2 - (n21 * p.1 + n22 * p.2 + m2) ^ 2 :=
    fun p hp => by have := hin p.1 p.2 hp; linarith
  have hc : ContinuousOn (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2 - 1) /
      (1 - (n11 * p.1 + n12 * p.2 + m1) ^ 2 - (n21 * p.1 + n22 * p.2 + m2) ^ 2)) K :=
    ContinuousOn.div (by fun_prop) (by fun_prop) (fun p hp => (hf p hp).ne')
  obtain ⟨O, hOK, hmin⟩ := hKc.exists_isMinOn ⟨(0, 0), by show (0 : ℝ) ^ 2 + 0 ^ 2 ≤ 1; norm_num⟩ hc
  rw [isMinOn_iff] at hmin
  have hfO := hf O hOK
  refine ⟨O.1, O.2, (O.1 ^ 2 + O.2 ^ 2 - 1) /
      (1 - (n11 * O.1 + n12 * O.2 + m1) ^ 2 - (n21 * O.1 + n22 * O.2 + m2) ^ 2), hOK, ?_, ?_, ?_⟩
  · have h0 := hmin (0, 0) (by show (0 : ℝ) ^ 2 + 0 ^ 2 ≤ 1; norm_num)
    have hf0 := hin 0 0 (by norm_num)
    dsimp only at h0
    refine lt_of_le_of_lt h0 (div_neg_of_neg_of_pos (by norm_num) (by linarith))
  · exact (div_mul_cancel₀ _ hfO.ne').symm
  · intro p1 p2 hp
    have h := hmin (p1, p2) hp
    have hfp : 0 < 1 - (n11 * p1 + n12 * p2 + m1) ^ 2 - (n21 * p1 + n22 * p2 + m2) ^ 2 := by
      have := hin p1 p2 hp; linarith
    dsimp only at h
    rwa [le_div_iff₀ hfp] at h

lemma p_pole (n11 n12 n21 n22 m1 m2 : ℝ)
    (hin : ∀ p1 p2 : ℝ, p1 ^ 2 + p2 ^ 2 ≤ 1 →
      (n11 * p1 + n12 * p2 + m1) ^ 2 + (n21 * p1 + n22 * p2 + m2) ^ 2 < 1) :
    ∃ o1 o2 κ : ℝ, o1 ^ 2 + o2 ^ 2 < 1 ∧ 0 < κ ∧
      (n11 * o1 + n12 * o2 + m1) ^ 2 + (n21 * o1 + n22 * o2 + m2) ^ 2 - 1 =
        κ * (o1 ^ 2 + o2 ^ 2 - 1) ∧
      (n11 * o1 + n12 * o2 + m1) * n11 + (n21 * o1 + n22 * o2 + m2) * n21 = κ * o1 ∧
      (n11 * o1 + n12 * o2 + m1) * n12 + (n21 * o1 + n22 * o2 + m2) * n22 = κ * o2 := by
  obtain ⟨o1, o2, ρ0, hO, hneg, hzero, hge⟩ := p_min n11 n12 n21 n22 m1 m2 hin
  exact p_pole_core n11 n12 n21 n22 m1 m2 hin o1 o2 ρ0 hO hneg hzero hge

/-! Part B: change of coordinates. -/

def p_z (o1 o2 p1 p2 : ℝ) : ℝ := 1 - o1 * p1 - o2 * p2

noncomputable def p_Fx (o1 o2 r1 r p1 p2 : ℝ) : ℝ := r * (p1 - o1) / (r1 * p_z o1 o2 p1 p2)

noncomputable def p_Fy (o1 o2 r1 p1 p2 : ℝ) : ℝ :=
  (o1 * o2 * (p1 - o1) + (1 - o1 ^ 2) * (p2 - o2)) / (r1 * p_z o1 o2 p1 p2)

noncomputable def p_U1 (r1 r x : ℝ) : ℝ := r1 * x / r

noncomputable def p_U2 (o1 o2 r1 r x y : ℝ) : ℝ := (r * y - o1 * o2 * x) / (r * r1)

def p_N (n11 n12 n21 n22 w1 w2 : ℝ) : ℝ := (n11 * w1 + n12 * w2) ^ 2 + (n21 * w1 + n22 * w2) ^ 2

noncomputable def p_e (n11 n12 n21 n22 o1 o2 r1 r κ x y : ℝ) : ℝ :=
  (o1 * r * x + o2 * y) ^ 2 / r1 ^ 2 +
    (1 - o1 ^ 2 - o2 ^ 2) / κ * p_N n11 n12 n21 n22 (p_U1 r1 r x) (p_U2 o1 o2 r1 r x y)

lemma p_N_nonneg (n11 n12 n21 n22 w1 w2 : ℝ) : 0 ≤ p_N n11 n12 n21 n22 w1 w2 := by
  unfold p_N; positivity

lemma p_e_quad (n11 n12 n21 n22 o1 o2 r1 r κ x y : ℝ) :
    p_e n11 n12 n21 n22 o1 o2 r1 r κ x y =
      p_e n11 n12 n21 n22 o1 o2 r1 r κ 1 0 * x ^ 2 +
      2 * ((p_e n11 n12 n21 n22 o1 o2 r1 r κ 1 1 - p_e n11 n12 n21 n22 o1 o2 r1 r κ 1 0 -
        p_e n11 n12 n21 n22 o1 o2 r1 r κ 0 1) / 2) * x * y +
      p_e n11 n12 n21 n22 o1 o2 r1 r κ 0 1 * y ^ 2 := by
  unfold p_e p_N p_U1 p_U2; ring

lemma p_U_F (o1 o2 r1 r p1 p2 : ℝ) (hz : p_z o1 o2 p1 p2 ≠ 0) (hr1 : r1 ^ 2 = 1 - o1 ^ 2)
    (hr1p : r1 ≠ 0) (hrp : r ≠ 0) :
    p_U1 r1 r (p_Fx o1 o2 r1 r p1 p2) = (p1 - o1) / p_z o1 o2 p1 p2 ∧
    p_U2 o1 o2 r1 r (p_Fx o1 o2 r1 r p1 p2) (p_Fy o1 o2 r1 p1 p2) =
      (p2 - o2) / p_z o1 o2 p1 p2 := by
  have hd1 : 1 - o1 ^ 2 ≠ 0 := by rw [← hr1]; positivity
  constructor
  · unfold p_U1 p_Fx; field_simp
  · have : p_U2 o1 o2 r1 r (p_Fx o1 o2 r1 r p1 p2) (p_Fy o1 o2 r1 p1 p2) =
        (1 - o1 ^ 2) * (p2 - o2) / (r1 ^ 2 * p_z o1 o2 p1 p2) := by
      unfold p_U2 p_Fx p_Fy; field_simp; ring
    rw [this, hr1]; field_simp

lemma p_dot (o1 o2 r1 r p1 p2 q1 q2 : ℝ) (hzp : p_z o1 o2 p1 p2 ≠ 0)
    (hzq : p_z o1 o2 q1 q2 ≠ 0) (hr1 : r1 ^ 2 = 1 - o1 ^ 2) (hr : r ^ 2 = 1 - o1 ^ 2 - o2 ^ 2)
    (hr1p : r1 ≠ 0) :
    p_Fx o1 o2 r1 r p1 p2 * p_Fx o1 o2 r1 r q1 q2 + p_Fy o1 o2 r1 p1 p2 * p_Fy o1 o2 r1 q1 q2 =
      1 + (p1 * q1 + p2 * q2 - 1) * (1 - o1 ^ 2 - o2 ^ 2) /
        (p_z o1 o2 p1 p2 * p_z o1 o2 q1 q2) := by
  have hd1 : 1 - o1 ^ 2 ≠ 0 := by rw [← hr1]; positivity
  have e1 : p_Fx o1 o2 r1 r p1 p2 * p_Fx o1 o2 r1 r q1 q2 =
      r ^ 2 * (p1 - o1) * (q1 - o1) / (r1 ^ 2 * (p_z o1 o2 p1 p2 * p_z o1 o2 q1 q2)) := by
    unfold p_Fx; field_simp
  have e2 : p_Fy o1 o2 r1 p1 p2 * p_Fy o1 o2 r1 q1 q2 =
      (o1 * o2 * (p1 - o1) + (1 - o1 ^ 2) * (p2 - o2)) *
        (o1 * o2 * (q1 - o1) + (1 - o1 ^ 2) * (q2 - o2)) /
          (r1 ^ 2 * (p_z o1 o2 p1 p2 * p_z o1 o2 q1 q2)) := by
    unfold p_Fy; field_simp
  rw [e1, e2, hr, hr1]
  unfold p_z at *
  field_simp
  ring

lemma p_qid (o1 o2 r1 r x y : ℝ) (hr1 : r1 ^ 2 = 1 - o1 ^ 2) (hr : r ^ 2 = 1 - o1 ^ 2 - o2 ^ 2)
    (hr1p : r1 ≠ 0) (hrp : r ≠ 0) :
    (o1 * r * x + o2 * y) ^ 2 / r1 ^ 2 =
      x ^ 2 + y ^ 2 - (1 - o1 ^ 2 - o2 ^ 2) * (p_U1 r1 r x ^ 2 + p_U2 o1 o2 r1 r x y ^ 2) := by
  have hd1 : 1 - o1 ^ 2 ≠ 0 := by rw [← hr1]; positivity
  have hd : 1 - o1 ^ 2 - o2 ^ 2 ≠ 0 := by rw [← hr]; positivity
  have e0 : (o1 * r * x + o2 * y) ^ 2 / r1 ^ 2 =
      (o1 ^ 2 * r ^ 2 * x ^ 2 + 2 * o1 * o2 * r * x * y + o2 ^ 2 * y ^ 2) / r1 ^ 2 := by ring
  have e1 : p_U1 r1 r x ^ 2 = r1 ^ 2 * x ^ 2 / r ^ 2 := by unfold p_U1; ring
  have e2 : p_U2 o1 o2 r1 r x y ^ 2 =
      (r ^ 2 * y ^ 2 - 2 * r * y * o1 * o2 * x + o1 ^ 2 * o2 ^ 2 * x ^ 2) / (r ^ 2 * r1 ^ 2) := by
    unfold p_U2; ring
  rw [e0, e1, e2, hr, hr1]
  field_simp
  ring

lemma p_g_id (n11 n12 n21 n22 m1 m2 o1 o2 κ : ℝ)
    (P1 : (n11 * o1 + n12 * o2 + m1) ^ 2 + (n21 * o1 + n22 * o2 + m2) ^ 2 - 1 =
        κ * (o1 ^ 2 + o2 ^ 2 - 1))
    (P2 : (n11 * o1 + n12 * o2 + m1) * n11 + (n21 * o1 + n22 * o2 + m2) * n21 = κ * o1)
    (P3 : (n11 * o1 + n12 * o2 + m1) * n12 + (n21 * o1 + n22 * o2 + m2) * n22 = κ * o2)
    (p1 p2 : ℝ) :
    (n11 * p1 + n12 * p2 + m1) ^ 2 + (n21 * p1 + n22 * p2 + m2) ^ 2 - 1 =
      p_N n11 n12 n21 n22 (p1 - o1) (p2 - o2) +
        κ * (2 * (o1 * p1 + o2 * p2) - 1 - (o1 ^ 2 + o2 ^ 2)) := by
  unfold p_N
  linear_combination P1 + 2 * (p1 - o1) * P2 + 2 * (p2 - o2) * P3

lemma p_e_F (n11 n12 n21 n22 m1 m2 o1 o2 κ r1 r p1 p2 : ℝ)
    (hg : (n11 * p1 + n12 * p2 + m1) ^ 2 + (n21 * p1 + n22 * p2 + m2) ^ 2 - 1 =
      p_N n11 n12 n21 n22 (p1 - o1) (p2 - o2) +
        κ * (2 * (o1 * p1 + o2 * p2) - 1 - (o1 ^ 2 + o2 ^ 2)))
    (hκ : κ ≠ 0) (hz : p_z o1 o2 p1 p2 ≠ 0) (hr1 : r1 ^ 2 = 1 - o1 ^ 2)
    (hr : r ^ 2 = 1 - o1 ^ 2 - o2 ^ 2) (hr1p : r1 ≠ 0) (hrp : r ≠ 0) :
    p_e n11 n12 n21 n22 o1 o2 r1 r κ (p_Fx o1 o2 r1 r p1 p2) (p_Fy o1 o2 r1 p1 p2) =
      1 + ((n11 * p1 + n12 * p2 + m1) ^ 2 + (n21 * p1 + n22 * p2 + m2) ^ 2 - 1) *
        (1 - o1 ^ 2 - o2 ^ 2) / (κ * p_z o1 o2 p1 p2 ^ 2) := by
  have hd := p_dot o1 o2 r1 r p1 p2 p1 p2 hz hz hr1 hr hr1p
  obtain ⟨hu1, hu2⟩ := p_U_F o1 o2 r1 r p1 p2 hz hr1 hr1p hrp
  unfold p_e
  rw [p_qid o1 o2 r1 r _ _ hr1 hr hr1p hrp, hu1, hu2, hg, sq (p_Fx o1 o2 r1 r p1 p2),
    sq (p_Fy o1 o2 r1 p1 p2), hd]
  unfold p_N
  field_simp
  ring

lemma p_Nlt (n11 n12 n21 n22 m1 m2 o1 o2 κ : ℝ)
    (hin : ∀ p1 p2 : ℝ, p1 ^ 2 + p2 ^ 2 ≤ 1 →
      (n11 * p1 + n12 * p2 + m1) ^ 2 + (n21 * p1 + n22 * p2 + m2) ^ 2 < 1)
    (hO : o1 ^ 2 + o2 ^ 2 < 1)
    (hg : ∀ p1 p2 : ℝ, (n11 * p1 + n12 * p2 + m1) ^ 2 + (n21 * p1 + n22 * p2 + m2) ^ 2 - 1 =
      p_N n11 n12 n21 n22 (p1 - o1) (p2 - o2) +
        κ * (2 * (o1 * p1 + o2 * p2) - 1 - (o1 ^ 2 + o2 ^ 2)))
    (w1 w2 : ℝ) (hw : 0 < w1 ^ 2 + w2 ^ 2) :
    p_N n11 n12 n21 n22 w1 w2 < κ * (w1 ^ 2 + w2 ^ 2) := by
  set s := w1 ^ 2 + w2 ^ 2 with hs
  set c := o1 * w1 + o2 * w2 with hc
  have hD : 0 < c ^ 2 + s * (1 - (o1 ^ 2 + o2 ^ 2)) := by nlinarith [sq_nonneg c]
  set q := Real.sqrt (c ^ 2 + s * (1 - (o1 ^ 2 + o2 ^ 2))) with hq
  have hq2 : q ^ 2 = c ^ 2 + s * (1 - (o1 ^ 2 + o2 ^ 2)) := Real.sq_sqrt hD.le
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqc : 0 < -c + q := by nlinarith
  set t := (-c + q) / s with htdef
  have ht0 : 0 < t := div_pos hqc hw
  have ht : s * t ^ 2 + 2 * c * t + (o1 ^ 2 + o2 ^ 2) - 1 = 0 := by
    have : s * t ^ 2 + 2 * c * t + (o1 ^ 2 + o2 ^ 2) - 1 =
        (q ^ 2 - (c ^ 2 + s * (1 - (o1 ^ 2 + o2 ^ 2)))) / s := by
      rw [htdef]; field_simp; ring
    rw [this, hq2, sub_self, zero_div]
  have hp : (o1 + t * w1) ^ 2 + (o2 + t * w2) ^ 2 ≤ 1 := by
    have : (o1 + t * w1) ^ 2 + (o2 + t * w2) ^ 2 =
        s * t ^ 2 + 2 * c * t + (o1 ^ 2 + o2 ^ 2) := by rw [hs, hc]; ring
    linarith
  have h := hin _ _ hp
  have h2 := hg (o1 + t * w1) (o2 + t * w2)
  have hN : p_N n11 n12 n21 n22 (o1 + t * w1 - o1) (o2 + t * w2 - o2) =
      t ^ 2 * p_N n11 n12 n21 n22 w1 w2 := by unfold p_N; ring
  have hk : κ * (s * t ^ 2 + 2 * c * t + (o1 ^ 2 + o2 ^ 2) - 1) = 0 := by rw [ht, mul_zero]
  have key : t ^ 2 * p_N n11 n12 n21 n22 w1 w2 < t ^ 2 * (κ * s) := by
    rw [hN] at h2
    have e : 2 * (o1 * (o1 + t * w1) + o2 * (o2 + t * w2)) - 1 - (o1 ^ 2 + o2 ^ 2) =
        (s * t ^ 2 + 2 * c * t + (o1 ^ 2 + o2 ^ 2) - 1) - s * t ^ 2 := by rw [hs, hc]; ring
    rw [e, mul_sub, hk] at h2
    nlinarith
  exact lt_of_mul_lt_mul_left key (sq_nonneg t)

lemma p_z_pos (o1 o2 p1 p2 : ℝ) (hO : o1 ^ 2 + o2 ^ 2 < 1) (hp : p1 ^ 2 + p2 ^ 2 ≤ 1) :
    0 < p_z o1 o2 p1 p2 := by
  unfold p_z; nlinarith [sq_nonneg (o1 - p1), sq_nonneg (o2 - p2)]

lemma p_z_ne (n11 n12 n21 n22 m1 m2 o1 o2 κ p1 p2 : ℝ) (hO : o1 ^ 2 + o2 ^ 2 < 1) (hκ : 0 < κ)
    (hg : (n11 * p1 + n12 * p2 + m1) ^ 2 + (n21 * p1 + n22 * p2 + m2) ^ 2 - 1 =
      p_N n11 n12 n21 n22 (p1 - o1) (p2 - o2) +
        κ * (2 * (o1 * p1 + o2 * p2) - 1 - (o1 ^ 2 + o2 ^ 2)))
    (hb : (n11 * p1 + n12 * p2 + m1) ^ 2 + (n21 * p1 + n22 * p2 + m2) ^ 2 = 1) :
    p_z o1 o2 p1 p2 ≠ 0 := by
  intro hz
  unfold p_z at hz
  have hN := p_N_nonneg n11 n12 n21 n22 (p1 - o1) (p2 - o2)
  have e : 2 * (o1 * p1 + o2 * p2) - 1 - (o1 ^ 2 + o2 ^ 2) = 1 - (o1 ^ 2 + o2 ^ 2) := by
    linarith
  rw [e, hb, sub_self] at hg
  nlinarith

lemma p_inj (o1 o2 p1 p2 q1 q2 : ℝ) (hd : 1 - o1 ^ 2 - o2 ^ 2 ≠ 0)
    (hzp : p_z o1 o2 p1 p2 ≠ 0) (hzq : p_z o1 o2 q1 q2 ≠ 0)
    (h1 : (p1 - o1) / p_z o1 o2 p1 p2 = (q1 - o1) / p_z o1 o2 q1 q2)
    (h2 : (p2 - o2) / p_z o1 o2 p1 p2 = (q2 - o2) / p_z o1 o2 q1 q2) :
    p1 = q1 ∧ p2 = q2 := by
  set zp := p_z o1 o2 p1 p2 with hzpdef
  set zq := p_z o1 o2 q1 q2 with hzqdef
  set w1 := (p1 - o1) / zp
  set w2 := (p2 - o2) / zp
  have hp1 : p1 = o1 + zp * w1 := by simp only [w1]; field_simp; ring
  have hp2 : p2 = o2 + zp * w2 := by simp only [w2]; field_simp; ring
  have hq1 : q1 = o1 + zq * w1 := by rw [h1]; field_simp; ring
  have hq2 : q2 = o2 + zq * w2 := by rw [h2]; field_simp; ring
  have ep : zp * (1 + o1 * w1 + o2 * w2) = 1 - o1 ^ 2 - o2 ^ 2 := by
    have : zp = 1 - o1 * p1 - o2 * p2 := rfl
    rw [hp1, hp2] at this
    linear_combination this
  have eq : zq * (1 + o1 * w1 + o2 * w2) = 1 - o1 ^ 2 - o2 ^ 2 := by
    have : zq = 1 - o1 * q1 - o2 * q2 := rfl
    rw [hq1, hq2] at this
    linear_combination this
  have hk : 1 + o1 * w1 + o2 * w2 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at ep; exact hd ep.symm
  have hzz : zp = zq := mul_right_cancel₀ hk (ep.trans eq.symm)
  constructor
  · rw [hp1, hq1, hzz]
  · rw [hp2, hq2, hzz]

lemma p_cross (o1 o2 p1 p2 q1 q2 zp zq : ℝ) (hzp : zp ≠ 0) (hzq : zq ≠ 0)
    (h1 : (q1 - o1) / zq = -((p1 - o1) / zp)) (h2 : (q2 - o2) / zq = -((p2 - o2) / zp)) :
    (p1 - o1) * (q2 - o2) - (p2 - o2) * (q1 - o1) = 0 := by
  rw [div_eq_iff hzq] at h1 h2
  rw [h1, h2]
  field_simp
  ring

theorem coreP (n11 n12 n21 n22 m1 m2 : ℝ) (_hdet : n11 * n22 - n12 * n21 ≠ 0)
    (hin : ∀ p1 p2 : ℝ, p1 ^ 2 + p2 ^ 2 ≤ 1 →
      (n11 * p1 + n12 * p2 + m1) ^ 2 + (n21 * p1 + n22 * p2 + m2) ^ 2 < 1)
    (t1 t2 b1 b2 : ZMod 8 → ℝ)
    (ht : ∀ i, t1 i ^ 2 + t2 i ^ 2 = 1)
    (hb : ∀ i, (n11 * b1 i + n12 * b2 i + m1) ^ 2 + (n21 * b1 i + n22 * b2 i + m2) ^ 2 = 1)
    (h1 : ∀ i, b1 i * t1 i + b2 i * t2 i = 1)
    (h2 : ∀ i, b1 (i + 1) * t1 i + b2 (i + 1) * t2 i = 1)
    (hinj : ∀ i j, b1 i = b1 j → b2 i = b2 j → i = j) :
    ∃ o1 o2 : ℝ, ∀ i,
      (b1 i - o1) * (b2 (i + 4) - o2) - (b2 i - o2) * (b1 (i + 4) - o1) = 0 := by
  obtain ⟨o1, o2, κ, hO, hκ, P1, P2, P3⟩ := p_pole n11 n12 n21 n22 m1 m2 hin
  have hd : 0 < 1 - o1 ^ 2 - o2 ^ 2 := by linarith
  have hd1 : 0 < 1 - o1 ^ 2 := by nlinarith [sq_nonneg o2]
  obtain ⟨r1, hr1, hr1p⟩ : ∃ r1 : ℝ, r1 ^ 2 = 1 - o1 ^ 2 ∧ 0 < r1 :=
    ⟨Real.sqrt (1 - o1 ^ 2), Real.sq_sqrt hd1.le, Real.sqrt_pos.mpr hd1⟩
  obtain ⟨r, hr, hrp⟩ : ∃ r : ℝ, r ^ 2 = 1 - o1 ^ 2 - o2 ^ 2 ∧ 0 < r :=
    ⟨Real.sqrt (1 - o1 ^ 2 - o2 ^ 2), Real.sq_sqrt hd.le, Real.sqrt_pos.mpr hd⟩
  have hg := p_g_id n11 n12 n21 n22 m1 m2 o1 o2 κ P1 P2 P3
  have hzb : ∀ i, p_z o1 o2 (b1 i) (b2 i) ≠ 0 := fun i =>
    p_z_ne n11 n12 n21 n22 m1 m2 o1 o2 κ (b1 i) (b2 i) hO hκ (hg _ _) (hb i)
  have hzt : ∀ i, p_z o1 o2 (t1 i) (t2 i) ≠ 0 := fun i =>
    (p_z_pos o1 o2 (t1 i) (t2 i) hO (ht i).le).ne'
  have hE : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
      p_e n11 n12 n21 n22 o1 o2 r1 r κ 1 0 * a ^ 2 +
      2 * ((p_e n11 n12 n21 n22 o1 o2 r1 r κ 1 1 - p_e n11 n12 n21 n22 o1 o2 r1 r κ 1 0 -
        p_e n11 n12 n21 n22 o1 o2 r1 r κ 0 1) / 2) * a * b +
      p_e n11 n12 n21 n22 o1 o2 r1 r κ 0 1 * b ^ 2 < 1 := by
    intro a b hab
    rw [← p_e_quad]
    unfold p_e
    rw [p_qid o1 o2 r1 r a b hr1 hr hr1p.ne' hrp.ne', hab]
    have hpos : 0 < p_U1 r1 r a ^ 2 + p_U2 o1 o2 r1 r a b ^ 2 := by
      by_contra hcon
      push Not at hcon
      have hu1 : p_U1 r1 r a ^ 2 = 0 := by nlinarith [sq_nonneg (p_U1 r1 r a), sq_nonneg (p_U2 o1 o2 r1 r a b)]
      have hu2 : p_U2 o1 o2 r1 r a b ^ 2 = 0 := by nlinarith [sq_nonneg (p_U1 r1 r a), sq_nonneg (p_U2 o1 o2 r1 r a b)]
      have ha : a = 0 := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hu1
        unfold p_U1 at this
        rcases mul_eq_zero.mp (div_eq_zero_iff.mp this |>.resolve_right hrp.ne') with h | h
        · exact absurd h hr1p.ne'
        · exact h
      have hb0 : b = 0 := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hu2
        unfold p_U2 at this
        rw [ha] at this
        have h' := div_eq_zero_iff.mp this |>.resolve_right (mul_ne_zero hrp.ne' hr1p.ne')
        simp only [mul_zero, sub_zero] at h'
        rcases mul_eq_zero.mp h' with h | h
        · exact absurd h hrp.ne'
        · exact h
      rw [ha, hb0] at hab; norm_num at hab
    have hlt := p_Nlt n11 n12 n21 n22 m1 m2 o1 o2 κ hin hO hg _ _ hpos
    have hm := mul_lt_mul_of_pos_left hlt (div_pos hd hκ)
    have e : (1 - o1 ^ 2 - o2 ^ 2) / κ * (κ * (p_U1 r1 r a ^ 2 + p_U2 o1 o2 r1 r a b ^ 2)) =
        (1 - o1 ^ 2 - o2 ^ 2) * (p_U1 r1 r a ^ 2 + p_U2 o1 o2 r1 r a b ^ 2) := by
      field_simp
    have hpos2 := mul_pos hd hpos
    linarith
  have hpsd : ∀ a b : ℝ, 0 ≤
      p_e n11 n12 n21 n22 o1 o2 r1 r κ 1 0 * a ^ 2 +
      2 * ((p_e n11 n12 n21 n22 o1 o2 r1 r κ 1 1 - p_e n11 n12 n21 n22 o1 o2 r1 r κ 1 0 -
        p_e n11 n12 n21 n22 o1 o2 r1 r κ 0 1) / 2) * a * b +
      p_e n11 n12 n21 n22 o1 o2 r1 r κ 0 1 * b ^ 2 := by
    intro a b
    rw [← p_e_quad]
    unfold p_e
    exact add_nonneg (by positivity) (mul_nonneg (div_nonneg hd.le hκ.le) (p_N_nonneg _ _ _ _ _ _))
  have ht' : ∀ i, p_Fx o1 o2 r1 r (t1 i) (t2 i) ^ 2 + p_Fy o1 o2 r1 (t1 i) (t2 i) ^ 2 = 1 := by
    intro i
    have := p_dot o1 o2 r1 r (t1 i) (t2 i) (t1 i) (t2 i) (hzt i) (hzt i) hr1 hr hr1p.ne'
    have e : t1 i * t1 i + t2 i * t2 i - 1 = 0 := by have := ht i; rw [sq, sq] at this; linarith
    rw [e, zero_mul, zero_div, add_zero] at this
    rw [sq, sq]; exact this
  have hx' : ∀ i,
      p_e n11 n12 n21 n22 o1 o2 r1 r κ 1 0 * p_Fx o1 o2 r1 r (b1 i) (b2 i) ^ 2 +
      2 * ((p_e n11 n12 n21 n22 o1 o2 r1 r κ 1 1 - p_e n11 n12 n21 n22 o1 o2 r1 r κ 1 0 -
        p_e n11 n12 n21 n22 o1 o2 r1 r κ 0 1) / 2) * p_Fx o1 o2 r1 r (b1 i) (b2 i) *
        p_Fy o1 o2 r1 (b1 i) (b2 i) +
      p_e n11 n12 n21 n22 o1 o2 r1 r κ 0 1 * p_Fy o1 o2 r1 (b1 i) (b2 i) ^ 2 = 1 := by
    intro i
    rw [← p_e_quad, p_e_F n11 n12 n21 n22 m1 m2 o1 o2 κ r1 r (b1 i) (b2 i) (hg _ _) hκ.ne'
      (hzb i) hr1 hr hr1p.ne' hrp.ne', hb i, sub_self, zero_mul, zero_div, add_zero]
  have h1' : ∀ i, p_Fx o1 o2 r1 r (b1 i) (b2 i) * p_Fx o1 o2 r1 r (t1 i) (t2 i) +
      p_Fy o1 o2 r1 (b1 i) (b2 i) * p_Fy o1 o2 r1 (t1 i) (t2 i) = 1 := by
    intro i
    rw [p_dot o1 o2 r1 r _ _ _ _ (hzb i) (hzt i) hr1 hr hr1p.ne', h1 i, sub_self, zero_mul,
      zero_div, add_zero]
  have h2' : ∀ i, p_Fx o1 o2 r1 r (b1 (i + 1)) (b2 (i + 1)) * p_Fx o1 o2 r1 r (t1 i) (t2 i) +
      p_Fy o1 o2 r1 (b1 (i + 1)) (b2 (i + 1)) * p_Fy o1 o2 r1 (t1 i) (t2 i) = 1 := by
    intro i
    rw [p_dot o1 o2 r1 r _ _ _ _ (hzb (i + 1)) (hzt i) hr1 hr hr1p.ne', h2 i, sub_self, zero_mul,
      zero_div, add_zero]
  have hinj' : ∀ i j, p_Fx o1 o2 r1 r (b1 i) (b2 i) = p_Fx o1 o2 r1 r (b1 j) (b2 j) →
      p_Fy o1 o2 r1 (b1 i) (b2 i) = p_Fy o1 o2 r1 (b1 j) (b2 j) → i = j := by
    intro i j hx hy
    obtain ⟨hi1, hi2⟩ := p_U_F o1 o2 r1 r (b1 i) (b2 i) (hzb i) hr1 hr1p.ne' hrp.ne'
    obtain ⟨hj1, hj2⟩ := p_U_F o1 o2 r1 r (b1 j) (b2 j) (hzb j) hr1 hr1p.ne' hrp.ne'
    rw [hx] at hi1
    rw [hx, hy] at hi2
    rw [hi1] at hj1
    rw [hi2] at hj2
    obtain ⟨e1, e2⟩ := p_inj o1 o2 (b1 i) (b2 i) (b1 j) (b2 j) hd.ne' (hzb i) (hzb j) hj1 hj2
    exact hinj i j e1 e2
  refine ⟨o1, o2, fun i => ?_⟩
  obtain ⟨hres1, hres2⟩ := coreN _ _ _ hE hpsd
    (fun i => p_Fx o1 o2 r1 r (t1 i) (t2 i)) (fun i => p_Fy o1 o2 r1 (t1 i) (t2 i))
    (fun i => p_Fx o1 o2 r1 r (b1 i) (b2 i)) (fun i => p_Fy o1 o2 r1 (b1 i) (b2 i))
    ht' hx' h1' h2' hinj' i
  obtain ⟨hi1, hi2⟩ := p_U_F o1 o2 r1 r (b1 i) (b2 i) (hzb i) hr1 hr1p.ne' hrp.ne'
  obtain ⟨hj1, hj2⟩ := p_U_F o1 o2 r1 r (b1 (i + 4)) (b2 (i + 4)) (hzb (i + 4)) hr1 hr1p.ne'
    hrp.ne'
  rw [hres1] at hj1
  rw [hres1, hres2] at hj2
  have k1 : p_U1 r1 r (-p_Fx o1 o2 r1 r (b1 i) (b2 i)) =
      -p_U1 r1 r (p_Fx o1 o2 r1 r (b1 i) (b2 i)) := by unfold p_U1; ring
  have k2 : p_U2 o1 o2 r1 r (-p_Fx o1 o2 r1 r (b1 i) (b2 i)) (-p_Fy o1 o2 r1 (b1 i) (b2 i)) =
      -p_U2 o1 o2 r1 r (p_Fx o1 o2 r1 r (b1 i) (b2 i)) (p_Fy o1 o2 r1 (b1 i) (b2 i)) := by
    unfold p_U2; ring
  rw [k1, hi1] at hj1
  rw [k2, hi2] at hj2
  exact p_cross o1 o2 (b1 i) (b2 i) (b1 (i + 4)) (b2 (i + 4)) _ _ (hzb i) (hzb (i + 4))
    hj1.symm hj2.symm




/-! ## End of the copy of `coreP` -/

abbrev t_E := EuclideanSpace ℝ (Fin 2)

/-! ### Pure real lemmas -/

lemma t_tan_real (t1 t2 d1 d2 : ℝ) (hd : d1 ^ 2 + d2 ^ 2 ≠ 0) (ht : t1 ^ 2 + t2 ^ 2 = 1)
    (H : ∀ c : ℝ, (t1 + c * d1) ^ 2 + (t2 + c * d2) ^ 2 = 1 → c * d1 = 0 ∧ c * d2 = 0) :
    t1 * d1 + t2 * d2 = 0 := by
  have hu : (t1 + (-2 * (t1 * d1 + t2 * d2) / (d1 ^ 2 + d2 ^ 2)) * d1) ^ 2 +
      (t2 + (-2 * (t1 * d1 + t2 * d2) / (d1 ^ 2 + d2 ^ 2)) * d2) ^ 2 = 1 := by
    rw [← ht]; field_simp; ring
  obtain ⟨h1, h2⟩ := H _ hu
  have h3 : (-2 * (t1 * d1 + t2 * d2) / (d1 ^ 2 + d2 ^ 2)) * (t1 * d1 + t2 * d2) = 0 := by
    linear_combination t1 * h1 + t2 * h2
  rcases mul_eq_zero.mp h3 with h | h
  · rcases div_eq_zero_iff.mp h with h' | h'
    · linarith
    · exact absurd h' hd
  · exact h

lemma t_ueq (b1 b2 t1 t2 : ℝ) (hb : b1 ^ 2 + b2 ^ 2 = 1) (ht : t1 ^ 2 + t2 ^ 2 = 1)
    (h : b1 * t1 + b2 * t2 = 1) : t1 = b1 ∧ t2 = b2 := by
  have h0 : (b1 - t1) ^ 2 + (b2 - t2) ^ 2 = 0 := by linear_combination hb + ht - 2 * h
  obtain ⟨e1, e2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h0
  have f1 := pow_eq_zero_iff two_ne_zero |>.mp e1
  have f2 := pow_eq_zero_iff two_ne_zero |>.mp e2
  constructor <;> linarith

lemma t_col (p1 p2 q1 q2 o1 o2 : ℝ) (hD : (q1 - p1) ^ 2 + (q2 - p2) ^ 2 ≠ 0)
    (h : (p1 - o1) * (q2 - o2) - (p2 - o2) * (q1 - o1) = 0) :
    ∃ r : ℝ, o1 = p1 + r * (q1 - p1) ∧ o2 = p2 + r * (q2 - p2) := by
  have hr := div_mul_cancel₀ ((o1 - p1) * (q1 - p1) + (o2 - p2) * (q2 - p2)) hD
  set r := ((o1 - p1) * (q1 - p1) + (o2 - p2) * (q2 - p2)) / ((q1 - p1) ^ 2 + (q2 - p2) ^ 2)
  refine ⟨r, ?_, ?_⟩
  · have hX : (o1 - p1 - r * (q1 - p1)) * ((q1 - p1) ^ 2 + (q2 - p2) ^ 2) = 0 := by
      linear_combination (-(q2 - p2)) * h + (-(q1 - p1)) * hr
    have := (mul_eq_zero.mp hX).resolve_right hD
    linarith
  · have hY : (o2 - p2 - r * (q2 - p2)) * ((q1 - p1) ^ 2 + (q2 - p2) ^ 2) = 0 := by
      linear_combination (q1 - p1) * h + (-(q2 - p2)) * hr
    have := (mul_eq_zero.mp hY).resolve_right hD
    linarith

lemma t_quad (v1 v2 w1 w2 x y z : ℝ) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : (v1 + x * w1) ^ 2 + (v2 + x * w2) ^ 2 = 1)
    (hy : (v1 + y * w1) ^ 2 + (v2 + y * w2) ^ 2 = 1)
    (hz : (v1 + z * w1) ^ 2 + (v2 + z * w2) ^ 2 = 1) : w1 = 0 ∧ w2 = 0 := by
  have e1 : (x - y) * ((w1 ^ 2 + w2 ^ 2) * (x + y) + 2 * (v1 * w1 + v2 * w2)) = 0 := by
    linear_combination hx - hy
  have e2 : (x - z) * ((w1 ^ 2 + w2 ^ 2) * (x + z) + 2 * (v1 * w1 + v2 * w2)) = 0 := by
    linear_combination hx - hz
  have f1 := (mul_eq_zero.mp e1).resolve_left (sub_ne_zero.mpr hxy)
  have f2 := (mul_eq_zero.mp e2).resolve_left (sub_ne_zero.mpr hxz)
  have e3 : (w1 ^ 2 + w2 ^ 2) * (y - z) = 0 := by linear_combination f1 - f2
  have f3 := (mul_eq_zero.mp e3).resolve_right (sub_ne_zero.mpr hyz)
  obtain ⟨e4, e5⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp f3
  exact ⟨pow_eq_zero_iff two_ne_zero |>.mp e4, pow_eq_zero_iff two_ne_zero |>.mp e5⟩

lemma t_par (u1 u2 a1 a2 n11 n12 m1 : ℝ) (hu : u1 ^ 2 + u2 ^ 2 = 1) (ha : a1 * u1 + a2 * u2 = 1) :
    n11 * a1 + n12 * a2 + m1 =
      (n11 * u1 + n12 * u2 + m1) + (-a1 * u2 + a2 * u1) * (-n11 * u2 + n12 * u1) := by
  linear_combination n11 * (u1 * ha - a1 * hu) + n12 * (u2 * ha - a2 * hu)

lemma t_sinj (u1 u2 x1 x2 y1 y2 : ℝ) (hu : u1 ^ 2 + u2 ^ 2 = 1) (hx : x1 * u1 + x2 * u2 = 1)
    (hy : y1 * u1 + y2 * u2 = 1) (h : -x1 * u2 + x2 * u1 = -y1 * u2 + y2 * u1) :
    x1 = y1 ∧ x2 = y2 := by
  constructor
  · linear_combination u1 * hx - x1 * hu - u1 * hy + y1 * hu - u2 * h
  · linear_combination u2 * hx - x2 * hu - u2 * hy + y2 * hu + u1 * h

lemma t_three (n11 n12 n21 n22 m1 m2 u1 u2 a1 a2 b1 b2 c1 c2 : ℝ)
    (hdet : n11 * n22 - n12 * n21 ≠ 0) (hu : u1 ^ 2 + u2 ^ 2 = 1)
    (ha : a1 * u1 + a2 * u2 = 1) (hb : b1 * u1 + b2 * u2 = 1) (hc : c1 * u1 + c2 * u2 = 1)
    (qa : (n11 * a1 + n12 * a2 + m1) ^ 2 + (n21 * a1 + n22 * a2 + m2) ^ 2 = 1)
    (qb : (n11 * b1 + n12 * b2 + m1) ^ 2 + (n21 * b1 + n22 * b2 + m2) ^ 2 = 1)
    (qc : (n11 * c1 + n12 * c2 + m1) ^ 2 + (n21 * c1 + n22 * c2 + m2) ^ 2 = 1)
    (hab : ¬ (a1 = b1 ∧ a2 = b2)) (hac : ¬ (a1 = c1 ∧ a2 = c2)) (hbc : ¬ (b1 = c1 ∧ b2 = c2)) :
    False := by
  have key : ∀ x1 x2 : ℝ, x1 * u1 + x2 * u2 = 1 →
      (n11 * x1 + n12 * x2 + m1) ^ 2 + (n21 * x1 + n22 * x2 + m2) ^ 2 = 1 →
      ((n11 * u1 + n12 * u2 + m1) + (-x1 * u2 + x2 * u1) * (-n11 * u2 + n12 * u1)) ^ 2 +
      ((n21 * u1 + n22 * u2 + m2) + (-x1 * u2 + x2 * u1) * (-n21 * u2 + n22 * u1)) ^ 2 = 1 := by
    intro x1 x2 hx hq
    rw [t_par u1 u2 x1 x2 n11 n12 m1 hu hx, t_par u1 u2 x1 x2 n21 n22 m2 hu hx] at hq
    exact hq
  obtain ⟨w1, w2⟩ := t_quad _ _ _ _ _ _ _
    (fun h => hab (t_sinj u1 u2 a1 a2 b1 b2 hu ha hb h))
    (fun h => hac (t_sinj u1 u2 a1 a2 c1 c2 hu ha hc h))
    (fun h => hbc (t_sinj u1 u2 b1 b2 c1 c2 hu hb hc h))
    (key a1 a2 ha qa) (key b1 b2 hb qb) (key c1 c2 hc qc)
  apply hdet
  linear_combination u1 * (n11 * w2 - n21 * w1) + u2 * (n12 * w2 - n22 * w1) -
    (n11 * n22 - n12 * n21) * hu

/-! ### Glue for EuclideanSpace ℝ (Fin 2) -/

lemma t_nsq (p : t_E) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

lemma t_ext {p q : t_E} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> simp [h0, h1]

lemma t_hD (P Q : t_E) (h : P ≠ Q) : (Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2 ≠ 0 := by
  intro h0
  apply h
  obtain ⟨e1, e2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h0
  have f1 := pow_eq_zero_iff two_ne_zero |>.mp e1
  have f2 := pow_eq_zero_iff two_ne_zero |>.mp e2
  apply t_ext <;> linarith

lemma t_lm (P Q : t_E) (r : ℝ) (j : Fin 2) :
    (AffineMap.lineMap P Q r : t_E) j = P j + r * (Q j - P j) := by
  rw [AffineMap.lineMap_apply]
  simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul]
  ring

lemma t_v0 (a b : ℝ) : (!₂[a, b] : t_E) 0 = a := by simp

lemma t_v1 (a b : ℝ) : (!₂[a, b] : t_E) 1 = b := by simp

lemma t_lin (k : t_E ≃ᵃ[ℝ] t_E) (v : t_E) : k v = k.linear v + k 0 := by
  have := k.map_vadd 0 v
  rwa [vadd_eq_add, add_zero, vadd_eq_add] at this

lemma t_coords (k : t_E ≃ᵃ[ℝ] t_E) : ∃ n11 n12 n21 n22 m1 m2 : ℝ, ∀ p : t_E,
    k p 0 = n11 * p 0 + n12 * p 1 + m1 ∧ k p 1 = n21 * p 0 + n22 * p 1 + m2 := by
  refine ⟨k.linear (EuclideanSpace.single 0 1) 0, k.linear (EuclideanSpace.single 1 1) 0,
    k.linear (EuclideanSpace.single 0 1) 1, k.linear (EuclideanSpace.single 1 1) 1,
    k 0 0, k 0 1, fun p => ?_⟩
  have hp : p = p 0 • EuclideanSpace.single 0 1 + p 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  have hl : k.linear p = p 0 • k.linear (EuclideanSpace.single 0 1) +
      p 1 • k.linear (EuclideanSpace.single 1 1) := by
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_smul]
  rw [t_lin k p, hl]
  constructor <;>
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

lemma t_det (k : t_E ≃ᵃ[ℝ] t_E) (n11 n12 n21 n22 m1 m2 : ℝ)
    (hc : ∀ p : t_E, k p 0 = n11 * p 0 + n12 * p 1 + m1 ∧ k p 1 = n21 * p 0 + n22 * p 1 + m2) :
    n11 * n22 - n12 * n21 ≠ 0 := by
  intro h
  have key : ∀ x y : ℝ, n11 * x + n12 * y = 0 → n21 * x + n22 * y = 0 → x = 0 ∧ y = 0 := by
    intro x y hx hy
    have he : k !₂[x, y] = k 0 := by
      apply t_ext
      · rw [(hc _).1, (hc _).1, t_v0, t_v1]; simp; linarith
      · rw [(hc _).2, (hc _).2, t_v0, t_v1]; simp; linarith
    have h0 := k.injective he
    have e0 := congrArg (fun q : t_E => q 0) h0
    have e1 := congrArg (fun q : t_E => q 1) h0
    simp only [PiLp.zero_apply] at e0 e1
    exact ⟨e0, e1⟩
  obtain ⟨a1, a2⟩ := key n22 (-n21) (by linear_combination h) (by ring)
  obtain ⟨b1, b2⟩ := key n12 (-n11) (by ring) (by linear_combination -h)
  have := (key 1 0 (by rw [neg_eq_zero.mp b2]; ring) (by rw [neg_eq_zero.mp a2]; ring)).1
  norm_num at this

lemma t_tangent (g : t_E ≃ᵃ[ℝ] t_E) (a b : t_E) (hab : a ≠ b)
    (h : ∃! p, p ∈ line[ℝ, a, b] ∧ p ∈ g '' Metric.sphere 0 1) :
    ∃ τ : t_E, τ 0 ^ 2 + τ 1 ^ 2 = 1 ∧ g.symm a 0 * τ 0 + g.symm a 1 * τ 1 = 1 ∧
      g.symm b 0 * τ 0 + g.symm b 1 * τ 1 = 1 := by
  obtain ⟨p, ⟨hpl, τ, hτs, rfl⟩, huniq⟩ := h
  have ha : a = g (g.symm a) := by simp
  have hb : b = g (g.symm b) := by simp
  set P := g.symm a
  set Q := g.symm b
  rw [ha, hb] at hpl huniq
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hpl
  rw [← AffineEquiv.apply_lineMap] at hr
  have hτ := g.injective hr
  subst hτ
  have hPQ : P ≠ Q := fun h => hab (by rw [ha, hb, h])
  have hτn : ‖(AffineMap.lineMap P Q r : t_E)‖ = 1 := by simpa using hτs
  have hu : (AffineMap.lineMap P Q r : t_E) 0 ^ 2 + (AffineMap.lineMap P Q r : t_E) 1 ^ 2 = 1 := by
    rw [← t_nsq, hτn]; norm_num
  have hs := t_tan_real _ _ (Q 0 - P 0) (Q 1 - P 1) (t_hD P Q hPQ) hu (fun c hc => by
    have hσ : ‖(AffineMap.lineMap P Q (r + c) : t_E)‖ = 1 := by
      have h2 := t_nsq (AffineMap.lineMap P Q (r + c) : t_E)
      rw [t_lm, t_lm] at h2
      rw [t_lm, t_lm] at hc
      have h3 : ‖(AffineMap.lineMap P Q (r + c) : t_E)‖ ^ 2 = 1 := by rw [h2, ← hc]; ring
      have h4 := norm_nonneg (AffineMap.lineMap P Q (r + c) : t_E)
      exact (pow_left_inj₀ h4 zero_le_one two_ne_zero).mp (by rw [h3, one_pow])
    have hmem := huniq (g (AffineMap.lineMap P Q (r + c)))
      ⟨by rw [AffineEquiv.apply_lineMap]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _,
       ⟨_, by simpa using hσ, rfl⟩⟩
    have he := g.injective hmem
    have e0 := congrArg (fun q : t_E => q 0) he
    have e1 := congrArg (fun q : t_E => q 1) he
    simp only [t_lm] at e0 e1
    constructor
    · linear_combination e0
    · linear_combination e1)
  refine ⟨_, hu, ?_, ?_⟩
  · rw [t_lm, t_lm] at hu hs ⊢
    linear_combination hu - r * hs
  · rw [t_lm, t_lm] at hu hs ⊢
    linear_combination hu + (1 - r) * hs

lemma t_weak (f g : t_E ≃ᵃ[ℝ] t_E) (A : ZMod 8 → t_E) (hAf : ∀ i, A i ∈ f '' Metric.sphere 0 1)
    (hhull : g '' Metric.sphere 0 1 ⊆ convexHull ℝ (Set.range A)) :
    ∀ p : t_E, ‖p‖ ≤ 1 → ‖f.symm (g p)‖ ≤ 1 := by
  have hK : Convex ℝ {x : t_E | ‖f.symm x‖ ≤ 1} := by
    have e : {x : t_E | ‖f.symm x‖ ≤ 1} = f.symm.toAffineMap ⁻¹' Metric.closedBall 0 1 := by
      ext x
      simp only [Set.mem_preimage, AffineEquiv.coe_toAffineMap, Metric.mem_closedBall,
        dist_zero_right]
      exact Iff.rfl
    rw [e]
    exact (convex_closedBall (0 : t_E) 1).affine_preimage f.symm.toAffineMap
  have hsub : Set.range A ⊆ {x | ‖f.symm x‖ ≤ 1} := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨s, hs, hsj⟩ := hAf j
    show ‖f.symm (A j)‖ ≤ 1
    rw [← hsj, AffineEquiv.symm_apply_apply]
    have : ‖s‖ = 1 := by simpa using hs
    linarith
  have hS : Convex ℝ {p : t_E | ‖f.symm (g p)‖ ≤ 1} := by
    have e : {p : t_E | ‖f.symm (g p)‖ ≤ 1} =
        (g.trans f.symm).toAffineMap ⁻¹' Metric.closedBall 0 1 := by
      ext x
      simp
    rw [e]
    exact (convex_closedBall (0 : t_E) 1).affine_preimage (g.trans f.symm).toAffineMap
  have hsph : Metric.sphere (0 : t_E) 1 ⊆ {p | ‖f.symm (g p)‖ ≤ 1} :=
    fun p hp => convexHull_min hsub hK (hhull ⟨p, hp, rfl⟩)
  intro p hp
  have : p ∈ convexHull ℝ (Metric.sphere (0 : t_E) 1) := by
    rw [convexHull_sphere_eq_closedBall 0 zero_le_one]
    simpa using hp
  exact convexHull_min hsph hS this

lemma t_si (k : t_E ≃ᵃ[ℝ] t_E) (hw : ∀ p : t_E, ‖p‖ ≤ 1 → ‖k p‖ ≤ 1) (p : t_E) (hp : ‖p‖ < 1) :
    ‖k p‖ < 1 := by
  by_contra hne
  have h1 : ‖k p‖ = 1 := le_antisymm (hw p hp.le) (not_lt.mp hne)
  set c := k.symm 0 with hc
  have hkc : k c = 0 := by simp [c]
  have hpos : 0 < ‖p - c‖ + 1 := by positivity
  set ε := (1 - ‖p‖) / (‖p - c‖ + 1) with hε
  have hε0 : 0 < ε := div_pos (by linarith) hpos
  have hεb : ε * ‖p - c‖ ≤ 1 - ‖p‖ := by
    rw [hε, div_mul_eq_mul_div, div_le_iff₀ hpos]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hu : ‖(AffineMap.lineMap c p (1 + ε) : t_E)‖ ≤ 1 := by
    have : (AffineMap.lineMap c p (1 + ε) : t_E) = p + ε • (p - c) := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      module
    rw [this]
    calc ‖p + ε • (p - c)‖ ≤ ‖p‖ + ‖ε • (p - c)‖ := norm_add_le _ _
      _ = ‖p‖ + ε * ‖p - c‖ := by rw [norm_smul, Real.norm_of_nonneg hε0.le]
      _ ≤ 1 := by linarith
  have hk : k (AffineMap.lineMap c p (1 + ε)) = (1 + ε) • k p := by
    rw [AffineEquiv.apply_lineMap, hkc, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    simp
  have := hw _ hu
  rw [hk, norm_smul, h1, Real.norm_of_nonneg (by linarith)] at this
  linarith

lemma t_sv (f g : t_E ≃ᵃ[ℝ] t_E) (A : ZMod 8 → t_E) (hAf : ∀ i, A i ∈ f '' Metric.sphere 0 1)
    (hhull : g '' Metric.sphere 0 1 ⊆ convexHull ℝ (Set.range A)) (u : t_E) (hu : ‖u‖ = 1)
    (h1 : ‖f.symm (g u)‖ = 1) : ∃ j, g u = A j := by
  by_contra hne
  push Not at hne
  set v := f.symm (g u) with hv
  have hconv : Convex ℝ {x : t_E | inner ℝ v (f.symm x) < 1} := by
    have hlin : IsLinearMap ℝ (fun y : t_E => inner ℝ v y) :=
      ⟨fun x y => inner_add_right v x y, fun c x => by simp [real_inner_smul_right]⟩
    exact (convex_halfSpace_lt hlin 1).affine_preimage f.symm.toAffineMap
  have hsub : Set.range A ⊆ {x | inner ℝ v (f.symm x) < 1} := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨s, hs, hsj⟩ := hAf j
    show inner ℝ v (f.symm (A j)) < 1
    rw [← hsj, AffineEquiv.symm_apply_apply]
    by_contra hge
    push Not at hge
    have hs1 : ‖s‖ = 1 := by simpa using hs
    have h0 : ‖v - s‖ ^ 2 = 0 :=
      le_antisymm (by rw [norm_sub_sq_real, h1, hs1]; linarith) (sq_nonneg _)
    have hvs : v = s := sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0))
    apply hne j
    rw [← hsj, ← hvs, hv, AffineEquiv.apply_symm_apply]
  have hgu : g u ∈ convexHull ℝ (Set.range A) := hhull ⟨u, by simpa using hu, rfl⟩
  have h2 : inner ℝ v (f.symm (g u)) < 1 := convexHull_min hsub hconv hgu
  rw [← hv, real_inner_self_eq_norm_sq, h1] at h2
  norm_num at h2

lemma t_z1 : ∀ i : ZMod 8, i - 1 ≠ i := by decide
lemma t_z2 : ∀ i : ZMod 8, i - 1 ≠ i + 1 := by decide
lemma t_z3 : ∀ i : ZMod 8, i ≠ i + 1 := by decide
lemma t_z4 : ∀ i : ZMod 8, i ≠ i + 4 := by decide

lemma t_dist (g : t_E ≃ᵃ[ℝ] t_E) (A : ZMod 8 → t_E) (hA : A.Injective) (i j : ZMod 8)
    (hij : i ≠ j) : ¬ (g.symm (A i) 0 = g.symm (A j) 0 ∧ g.symm (A i) 1 = g.symm (A j) 1) :=
  fun ⟨h0, h1⟩ => hij (hA (g.symm.injective (t_ext h0 h1)))

lemma t_qB (f g : t_E ≃ᵃ[ℝ] t_E) (A : ZMod 8 → t_E) (hAf : ∀ i, A i ∈ f '' Metric.sphere 0 1)
    (n11 n12 n21 n22 m1 m2 : ℝ)
    (hc : ∀ p : t_E, f.symm (g p) 0 = n11 * p 0 + n12 * p 1 + m1 ∧
      f.symm (g p) 1 = n21 * p 0 + n22 * p 1 + m2) (i : ZMod 8) :
    (n11 * g.symm (A i) 0 + n12 * g.symm (A i) 1 + m1) ^ 2 +
      (n21 * g.symm (A i) 0 + n22 * g.symm (A i) 1 + m2) ^ 2 = 1 := by
  have h1 : ‖f.symm (g (g.symm (A i)))‖ = 1 := by
    obtain ⟨s, hs, hsi⟩ := hAf i
    rw [AffineEquiv.apply_symm_apply, ← hsi, AffineEquiv.symm_apply_apply]
    simpa using hs
  have h2 := t_nsq (f.symm (g (g.symm (A i))))
  rw [h1, (hc _).1, (hc _).2] at h2
  linarith

lemma t_hin (f g : t_E ≃ᵃ[ℝ] t_E) (A : ZMod 8 → t_E) (hA : A.Injective)
    (hAf : ∀ i, A i ∈ f '' Metric.sphere 0 1)
    (hhull : g '' Metric.sphere 0 1 ⊆ convexHull ℝ (Set.range A))
    (n11 n12 n21 n22 m1 m2 : ℝ)
    (hc : ∀ p : t_E, f.symm (g p) 0 = n11 * p 0 + n12 * p 1 + m1 ∧
      f.symm (g p) 1 = n21 * p 0 + n22 * p 1 + m2)
    (hdet : n11 * n22 - n12 * n21 ≠ 0) (τ : ZMod 8 → t_E)
    (hτ0 : ∀ i, τ i 0 ^ 2 + τ i 1 ^ 2 = 1)
    (hτ1 : ∀ i, g.symm (A i) 0 * τ i 0 + g.symm (A i) 1 * τ i 1 = 1)
    (hτ2 : ∀ i, g.symm (A (i + 1)) 0 * τ i 0 + g.symm (A (i + 1)) 1 * τ i 1 = 1) :
    ∀ p : t_E, ‖p‖ ≤ 1 → ‖f.symm (g p)‖ < 1 := by
  have hw := t_weak f g A hAf hhull
  intro p hp
  rcases hp.lt_or_eq with h | h
  · exact t_si (g.trans f.symm) hw p h
  by_contra hne
  have h1 : ‖f.symm (g p)‖ = 1 := le_antisymm (hw p hp) (not_lt.mp hne)
  obtain ⟨j, hj⟩ := t_sv f g A hAf hhull p h h1
  have hpB : p = g.symm (A j) := by rw [← hj, AffineEquiv.symm_apply_apply]
  subst hpB
  have hu := t_nsq (g.symm (A j))
  rw [h] at hu
  have htj := t_ueq _ _ _ _ (by linarith) (hτ0 j) (hτ1 j)
  have hτ2' := hτ2 (j - 1)
  rw [sub_add_cancel] at hτ2'
  have htj' := t_ueq _ _ _ _ (by linarith) (hτ0 (j - 1)) hτ2'
  have ha := hτ1 (j - 1)
  rw [htj'.1, htj'.2] at ha
  have hc' := hτ2 j
  rw [htj.1, htj.2] at hc'
  exact t_three n11 n12 n21 n22 m1 m2 (g.symm (A j) 0) (g.symm (A j) 1)
    (g.symm (A (j - 1)) 0) (g.symm (A (j - 1)) 1) (g.symm (A j) 0) (g.symm (A j) 1)
    (g.symm (A (j + 1)) 0) (g.symm (A (j + 1)) 1) hdet (by linarith) ha
    (by linear_combination -hu) hc'
    (t_qB f g A hAf _ _ _ _ _ _ hc _) (t_qB f g A hAf _ _ _ _ _ _ hc _)
    (t_qB f g A hAf _ _ _ _ _ _ hc _)
    (t_dist g A hA _ _ (t_z1 j)) (t_dist g A hA _ _ (t_z2 j)) (t_dist g A hA _ _ (t_z3 j))

lemma t_fin (g : t_E ≃ᵃ[ℝ] t_E) (a b : t_E) (hab : a ≠ b) (o1 o2 : ℝ)
    (h : (g.symm a 0 - o1) * (g.symm b 1 - o2) - (g.symm a 1 - o2) * (g.symm b 0 - o1) = 0) :
    g !₂[o1, o2] ∈ line[ℝ, a, b] := by
  have hPQ : g.symm a ≠ g.symm b := fun h => hab (g.symm.injective h)
  obtain ⟨r, hr0, hr1⟩ := t_col _ _ _ _ _ _ (t_hD _ _ hPQ) h
  have he : (!₂[o1, o2] : t_E) = AffineMap.lineMap (g.symm a) (g.symm b) r :=
    t_ext (by rw [t_v0, t_lm, hr0]) (by rw [t_v1, t_lm, hr1])
  rw [he, AffineEquiv.apply_lineMap, AffineEquiv.apply_symm_apply, AffineEquiv.apply_symm_apply]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

theorem top : ∀ (f g : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (A : ZMod 8 → EuclideanSpace ℝ (Fin 2)), A.Injective → (∀ i, A i ∈ f '' Metric.sphere 0 1) →
    g '' Metric.sphere 0 1 ⊆ convexHull ℝ (Set.range A) →
    (∀ i, ∃! p, p ∈ line[ℝ, A i, A (i + 1)] ∧ p ∈ g '' Metric.sphere 0 1) →
    ∃ O, ∀ i, O ∈ line[ℝ, A i, A (i + 4)] := by
  intro f g A hA hAf hhull htan
  obtain ⟨n11, n12, n21, n22, m1, m2, hc⟩ := t_coords (g.trans f.symm)
  have hc' : ∀ p : t_E, f.symm (g p) 0 = n11 * p 0 + n12 * p 1 + m1 ∧
      f.symm (g p) 1 = n21 * p 0 + n22 * p 1 + m2 := hc
  have hdet := t_det _ _ _ _ _ _ _ hc
  have htau := fun i => t_tangent g (A i) (A (i + 1)) (hA.ne (t_z3 i)) (htan i)
  choose τ hτ0 hτ1 hτ2 using htau
  have hin := t_hin f g A hA hAf hhull _ _ _ _ _ _ hc' hdet τ hτ0 hτ1 hτ2
  have hin' : ∀ p1 p2 : ℝ, p1 ^ 2 + p2 ^ 2 ≤ 1 →
      (n11 * p1 + n12 * p2 + m1) ^ 2 + (n21 * p1 + n22 * p2 + m2) ^ 2 < 1 := by
    intro p1 p2 hp
    have hn := t_nsq !₂[p1, p2]
    rw [t_v0, t_v1] at hn
    have hle : ‖(!₂[p1, p2] : t_E)‖ ≤ 1 :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (by rw [one_pow, hn]; exact hp)
    have hlt := hin _ hle
    have hq := t_nsq (f.symm (g !₂[p1, p2]))
    rw [(hc' _).1, (hc' _).2, t_v0, t_v1] at hq
    rw [← hq]
    exact pow_lt_one₀ (norm_nonneg _) hlt two_ne_zero
  obtain ⟨o1, o2, ho⟩ := coreP n11 n12 n21 n22 m1 m2 hdet hin' (fun i => τ i 0) (fun i => τ i 1)
    (fun i => g.symm (A i) 0) (fun i => g.symm (A i) 1) hτ0 (t_qB f g A hAf _ _ _ _ _ _ hc')
    hτ1 hτ2 (fun i j h0 h1 => by
      by_contra hij
      exact t_dist g A hA i j hij ⟨h0, h1⟩)
  exact ⟨g !₂[o1, o2], fun i => t_fin g _ _ (hA.ne (t_z4 i)) o1 o2 (ho i)⟩

end MO393

theorem OMA.solution : type_of% @OMA.S_mo_393569.main := MO393.top
