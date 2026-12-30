/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 13:28:08 +08:00
-/
module

public import Mathlib.CategoryTheory.Equivalence

/-! # Equivalences with prescribed object preimages

Given a fully faithful functor and chosen object lifts, the inverse sends
each object to its lift by definition. The counit is the prescribed
comparison. These formulas also apply when isomorphic objects carry
different labels.

The fully faithful construction and its computation rules were introduced
by Ce Shen in `CatLib.CategoryTheory.Linear.ChosenInverse`.
-/

@[expose] public section
namespace CatLib
open CategoryTheory
variable {H K : Type*} [Category* H] [Category* K]
  (J : H ⥤ K) (ff : J.FullyFaithful) (X : K → H) (iso : ∀ Y, J.obj (X Y) ≅ Y)

/-- Lift `f : Y ⟶ Z` to the unique morphism whose image is
`e_Y ≫ f ≫ e_Z⁻¹`. In particular the lifted object is definitionally `X Y`. -/
def chosenInverse : K ⥤ H where
  obj := X
  map {Y Z} f := ff.preimage ((iso Y).hom ≫ f ≫ (iso Z).inv)
  map_id Y := ff.map_injective (by simp)
  map_comp f g := ff.map_injective (by simp)

/-- The given fully faithful functor and the prescribed object lifts form
an equivalence with counit `e_Y : J(X_Y) ≅ Y`. -/
def equivalenceOfLifts : H ≌ K where
  functor := J
  inverse := chosenInverse J ff X iso
  unitIso := NatIso.ofComponents (fun V => (ff.preimageIso (iso (J.obj V))).symm)
    (fun f => ff.map_injective (by simp [chosenInverse]))
  counitIso := NatIso.ofComponents iso (by simp [chosenInverse])
  functor_unitIso_comp V := by
    change J.map (ff.preimage (iso (J.obj V)).inv) ≫ (iso (J.obj V)).hom = _
    rw [ff.map_preimage, Iso.inv_hom_id]

@[simp] theorem equivalenceOfLifts_functor : (equivalenceOfLifts J ff X iso).functor = J := rfl

@[simp] theorem equivalenceOfLifts_inverse_obj (Y : K) :
    (equivalenceOfLifts J ff X iso).inverse.obj Y = X Y := rfl

theorem equivalenceOfLifts_inverse_map {Y Z : K} (f : Y ⟶ Z) :
    (equivalenceOfLifts J ff X iso).inverse.map f =
      ff.preimage ((iso Y).hom ≫ f ≫ (iso Z).inv) := rfl

@[simp] theorem equivalenceOfLifts_map_inverse_map {Y Z : K} (f : Y ⟶ Z) :
    J.map ((equivalenceOfLifts J ff X iso).inverse.map f) =
      (iso Y).hom ≫ f ≫ (iso Z).inv := ff.map_preimage _

@[simp] theorem equivalenceOfLifts_counitIso_app (Y : K) :
    (equivalenceOfLifts J ff X iso).counitIso.app Y = iso Y := rfl

end CatLib
