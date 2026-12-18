import OMAStatements.S_mo_482538
import Mathlib

-- Credit: @LordMike. Shortened from the merged proof of mo-482538 (same idea, a smaller group).
-- Source: MathOverflow 482538. G = C2 x C2 with characters c 0, c 1, c 2: the G-sets G + 2 points and
-- G/H0 + G/H1 + G/H2 are not isomorphic (only the first has a fixed point), but the 0/1 matrix M below
-- intertwines their permutation representations and has the inverse N.

abbrev G := ℤˣ × ℤˣ
abbrev X := G ⊕ Fin 2
abbrev Y := Fin 3 × ℤˣ

def c (g : G) (i : Fin 3) : ℤˣ := ![g.1, g.2, g.1 * g.2] i

instance : MulAction G X where
  smul g := Sum.map (g * ·) id
  one_smul := by decide
  mul_smul := by decide

instance : MulAction G Y where
  smul g y := (y.1, c g y.1 * y.2)
  one_smul := by decide
  mul_smul := by decide

def M : Matrix Y X ℚ := fun y x =>
  x.elim (fun g => if c g y.1 = y.2 then 1 else 0) fun j => if y.1.1 = j.1 then 1 else 0

def N : Matrix X Y ℚ := fun x y =>
  x.elim (fun g => ((if y.1 = 2 then 1 else 0) + if c g y.1 = y.2 then 1 else -1) / 4)
    fun j => ((if y.1.1 = j.1 then 1 else 0) - if y.1 = 2 then 1 else 0) / 2

theorem OMA.solution : type_of% @OMA.S_mo_482538.main :=
  ⟨G, inferInstance, inferInstance, X, Y, inferInstance, inferInstance, inferInstance, inferInstance,
    fun ⟨e, h⟩ => by
      obtain ⟨g, hg⟩ := (by decide : ∀ y : Y, ∃ g : G, g • y ≠ y) (e (.inr 0))
      exact hg (h g _).symm,
    .ofLinear M.toLin' N.toLin'
      (by rw [← Matrix.toLin'_mul, (by decide +kernel : M * N = 1), Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, (by decide +kernel : N * M = 1), Matrix.toLin'_one]),
    fun g f y => Fintype.sum_equiv (MulAction.toPerm g⁻¹) (fun x => M y x * f (g⁻¹ • x))
      (fun x => M (g⁻¹ • y) x * f x) fun x => by
      rw [← (by decide +kernel : ∀ (g : G) (p : Y × X), M (g • p.1) (g • p.2) = M p.1 p.2) g⁻¹ (y, x)]
      rfl⟩
