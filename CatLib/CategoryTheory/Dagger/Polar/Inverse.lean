/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:37:15 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Polar.Product

/-! # Inverses and unitary composites in polar decomposition

The unitary polar factor commutes with inversion. If two isomorphisms
compose to a unitary, their unitary factors have that same composite.
-/

@[expose] public section
noncomputable section
namespace CatLib.CStarCategory
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]
  {X Y Z : C}

/-- The phase of the inverse is the inverse phase. -/
theorem phase_symm (f : X ≅ Y) : phase f.symm = (phase f).symm := by
  apply Iso.ext
  apply polar_unique _ _ (phase_unitary f).symm
  have h := (modulus_positive f).inv.sandwich (phase f).inv
  rw [show dagger (phase f).inv = (phase f).hom from (phase_unitary f).symm, ← Category.assoc, ← Iso.trans_inv,
    (show modulus f ≪≫ phase f = f from Iso.ext (polar f))] at h
  exact h

/-- Polar replacement respects a product already known to be unitary. -/
theorem phase_comp_of_unitary (f : X ≅ Y) (g : Y ≅ Z) (h : IsUnitaryIso (f ≪≫ g)) :
    phase f ≪≫ phase g = f ≪≫ g := by
  have hg : phase g = phase f.symm ≪≫ f ≪≫ g := by
    apply Iso.ext
    simpa using phase_post f.symm (f ≪≫ g) h
  rw [hg, phase_symm]
  simp

end CatLib.CStarCategory
