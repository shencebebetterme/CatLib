/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:59:58 +08:00
-/
/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Dagger
public import Mathlib.CategoryTheory.EqToHom

/-! # Adjoints of isomorphisms -/
@[expose] public section

namespace CatLib
open CategoryTheory

namespace DaggerCategory
variable {C : Type*} [Category* C] [DaggerCategory C]

theorem dagger_hom_comp_dagger_inv {X Y : C} (e : X ≅ Y) :
    dagger e.hom ≫ dagger e.inv = 𝟙 Y := by
  rw [← dagger_comp, e.inv_hom_id, dagger_id]

theorem dagger_inv_comp_dagger_hom {X Y : C} (e : X ≅ Y) :
    dagger e.inv ≫ dagger e.hom = 𝟙 X := by
  rw [← dagger_comp, e.hom_inv_id, dagger_id]

/-- The dagger of an isomorphism is an isomorphism, with inverse the dagger of the inverse. -/
@[simps]
def daggerIso {X Y : C} (e : X ≅ Y) : Y ≅ X where
  hom := dagger e.hom
  inv := dagger e.inv
  hom_inv_id := dagger_hom_comp_dagger_inv e
  inv_hom_id := dagger_inv_comp_dagger_hom e

end DaggerCategory

namespace IsUnitaryIso
variable {C : Type*} [Category* C] [DaggerCategory C] {X Y Z : C}

theorem refl (X : C) : IsUnitaryIso (Iso.refl X) := DaggerCategory.dagger_id X

theorem trans {e : X ≅ Y} {d : Y ≅ Z} (he : IsUnitaryIso e) (hd : IsUnitaryIso d) :
    IsUnitaryIso (e ≪≫ d) := by
  change dagger (e.hom ≫ d.hom) = _
  rw [DaggerCategory.dagger_comp,he,hd]
  rfl

theorem transport (e : X = Y) : IsUnitaryIso (eqToIso e) := by
  subst e
  exact refl X

theorem dagger_hom {e : X ≅ Y} (h : IsUnitaryIso e) : dagger e.hom = e.inv := h

theorem dagger_inv {e : X ≅ Y} (h : IsUnitaryIso e) : dagger e.inv = e.hom := h.symm

end IsUnitaryIso

/-- Transport commutes with taking adjoints and reverses the equality. -/
theorem DaggerCategory.dagger_eqToHom {C : Type*} [Category* C] [DaggerCategory C]
    {X Y : C} (h : X = Y) : dagger (eqToHom h) = eqToHom h.symm :=
  IsUnitaryIso.transport h

end CatLib
