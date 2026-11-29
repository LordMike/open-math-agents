import OMAReductions.R_mo_292721_R1
import Mathlib
-- Credit: @LordMike

/-! Conjugation by `g` fixes the normal subgroup `H` and maps `⟨H, x⟩` onto `⟨H, g x g⁻¹⟩`. -/

theorem OMA.solution : OMA.R_mo_292721_R1.H1 := by
  intro G _ _ H _ hN hx _
  obtain ⟨x, hx⟩ := hx
  refine ⟨x, fun g => ?_⟩
  have e := congrArg (Subgroup.map (MulAut.conj g : G →* G)) hx
  rw [Subgroup.map_sup, MonoidHom.map_zpowers,
    Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective] at e
  have hH : H.map (MulAut.conj g : G →* G) = H := @Subgroup.Normal.map_conj_eq _ _ H hN g
  rw [hH] at e
  simpa using e
