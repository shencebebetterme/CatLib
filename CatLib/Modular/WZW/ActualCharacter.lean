/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:41:11 +08:00
-/
module

public import CatLib.Modular.WZW.AlcoveCharacter

/-! # Character values of the actual finite highest weight modules -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
variable {t : DynkinType} {k : ℕ} (a b : Weight t k)

/-- Sum over the integral weight basis, evaluated at the shifted point `b+ρ`. -/
def actualCharacter : ℂ :=
  letI := a.alcoveFintype
  ∑ i, t.phase k b (t.dynkinCoordinates.symm (a.alcoveModule.p.degree i))

theorem actualCharacter_eq (h : a.HasAlcoveCharacter) :
    a.actualCharacter b = t.character k a.val b :=
  letI := a.alcoveFintype
  t.character_of_weights k a.alcoveModule.p a h b

end CatLib.WZW.Weight
