/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:31:15 +08:00
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Functor

/-! # Equivalences with chosen object lifts

Given a fully faithful functor `J : H ⥤ K` and isomorphisms
`e_Y : J(X_Y) ≅ Y`, choose `Y ↦ X_Y` as the inverse on objects.
The counit is precisely `e`. In particular the chosen objects retain any
extra labels, even when several different labels give isomorphic zero objects.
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

instance [Preadditive H] [Preadditive K] [J.Additive] :
    (equivalenceOfLifts J ff X iso).functor.Additive := inferInstanceAs J.Additive

instance {k : Type*} [Semiring k] [Preadditive H] [Preadditive K]
    [Linear k H] [Linear k K] [J.Linear k] :
    (equivalenceOfLifts J ff X iso).functor.Linear k := inferInstanceAs (J.Linear k)

instance [MonoidalCategory H] [MonoidalCategory K] [J.Monoidal] :
    (equivalenceOfLifts J ff X iso).functor.Monoidal := inferInstanceAs J.Monoidal

end CatLib
