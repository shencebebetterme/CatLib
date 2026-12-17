/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:31:59 +08:00
-/
import CatLib.CategoryTheory.Linear.ChosenInverse

/-! The inverse functor remembers prescribed labels, including on zero objects. -/

open CategoryTheory CatLib
variable {H K : Type*} [Category* H] [Category* K]
  (J : H ⥤ K) (ff : J.FullyFaithful) (X : K → H) (iso : ∀ Y, J.obj (X Y) ≅ Y)

example : (equivalenceOfLifts J ff X iso).functor = J := rfl
example (Y : K) : (equivalenceOfLifts J ff X iso).inverse.obj Y = X Y := rfl
example (Y : K) : (equivalenceOfLifts J ff X iso).counitIso.app Y = iso Y := rfl
example {Y Z : K} (f : Y ⟶ Z) :
    J.map ((equivalenceOfLifts J ff X iso).inverse.map f) = (iso Y).hom ≫ f ≫ (iso Z).inv :=
  equivalenceOfLifts_map_inverse_map J ff X iso f

section Linear
variable [Preadditive H] [Preadditive K] [J.Additive] {k : Type*} [Semiring k]
  [Linear k H] [Linear k K] [J.Linear k]

example : (equivalenceOfLifts J ff X iso).functor.Additive := inferInstance
example : (equivalenceOfLifts J ff X iso).inverse.Additive := inferInstance
example : (equivalenceOfLifts J ff X iso).functor.Linear k := inferInstance
example : (equivalenceOfLifts J ff X iso).inverse.Linear k := inferInstance
end Linear

example [MonoidalCategory H] [MonoidalCategory K] [J.Monoidal] :
    (equivalenceOfLifts J ff X iso).functor.Monoidal := inferInstance

section Tags
variable {G : Type*} (d : K → G)
local notation "π" => (Prod.snd : G × K → K)

/-- Forgetting tags is an equivalence. Its inverse can attach any prescribed
tag to an object, even when distinct tags define isomorphic objects. -/
example (Y : K) :
    ((equivalenceOfLifts (inducedFunctor π) (fullyFaithfulInducedFunctor π)
      (fun Z => (d Z,Z)) (fun _ => Iso.refl _)).inverse.obj Y).1 = d Y := rfl
end Tags

#print axioms chosenInverse
#print axioms equivalenceOfLifts
#print axioms equivalenceOfLifts_map_inverse_map
