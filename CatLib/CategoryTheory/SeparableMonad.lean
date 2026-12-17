/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 22:16:41 +08:00
-/
module

public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-! # Separable monads

A section of the multiplication which respects both monad actions splits
the free-forgetful counit at every algebra. This is the categorical form
of the splitting argument for modules over a separable algebra.
-/

@[expose] public section
namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] (T : Monad C)

/-- A section of monad multiplication in the category of bimodules over the monad. -/
structure MonadSeparation where
  sectionMap : (T : C ⥤ C) ⟶ (T : C ⥤ C) ⋙ T
  section_mul (X : C) : sectionMap.app X ≫ T.μ.app X = 𝟙 _
  left_linear (X : C) : T.μ.app X ≫ sectionMap.app X =
    T.map (sectionMap.app X) ≫ T.μ.app (T.obj X)
  right_linear (X : C) : T.μ.app X ≫ sectionMap.app X =
    sectionMap.app (T.obj X) ≫ T.map (T.μ.app X)

namespace MonadSeparation
variable {T} (s : MonadSeparation T) (R : T.Algebra)

/-- The underlying map of the free-module splitting. -/
def liftMap : R.A ⟶ T.obj R.A := T.η.app R.A ≫ s.sectionMap.app R.A ≫ T.map R.a

/-- The section of the action is natural in algebra maps, `T(f) ∘ s_R = s_S ∘ f`. -/
@[reassoc] theorem liftMap_naturality {S : T.Algebra} (f : R ⟶ S) :
    f.f ≫ s.liftMap S = s.liftMap R ≫ T.map f.f := by
  unfold liftMap
  have nat : f.f ≫ T.η.app S.A = T.η.app R.A ≫ T.map f.f := T.η.naturality _
  rw [← Category.assoc, nat, Category.assoc, s.sectionMap.naturality_assoc]
  simp only [Functor.comp_map, Category.assoc, ← T.map_comp, f.h]

/-- On a free algebra `T(X)`, the section is the original map `s_X : TX ⟶ T²X`. -/
@[simp] theorem liftMap_free (X : C) : s.liftMap (T.free.obj X) = s.sectionMap.app X := by
  change T.η.app (T.obj X) ≫ s.sectionMap.app (T.obj X) ≫ T.map (T.μ.app X) = _
  rw [← s.right_linear, ← Category.assoc, T.left_unit, Category.id_comp]

private theorem action_lift : R.a ≫ s.liftMap R = s.sectionMap.app R.A ≫ T.map R.a := by
  unfold liftMap
  have natural : R.a ≫ T.η.app R.A = T.η.app _ ≫ T.map R.a := T.η.naturality R.a
  rw [← Category.assoc R.a, natural, Category.assoc, s.sectionMap.naturality_assoc]
  change T.η.app (T.obj R.A) ≫ s.sectionMap.app (T.obj R.A) ≫ T.map (T.map R.a) ≫ T.map R.a = _
  rw [← T.map_comp, ← R.assoc, T.map_comp, ← Category.assoc (s.sectionMap.app _),
    ← s.right_linear, Category.assoc, ← Category.assoc, T.left_unit, Category.id_comp]

theorem lift_linear : T.map (s.liftMap R) ≫ T.μ.app R.A = R.a ≫ s.liftMap R := by
  rw [action_lift]
  unfold liftMap
  simp only [Functor.map_comp, Category.assoc]
  have natural : T.map (T.map R.a) ≫ T.μ.app R.A = T.μ.app _ ≫ T.map R.a := T.μ.naturality R.a
  rw [natural, ← Category.assoc (T.map (s.sectionMap.app _)), ← s.left_linear,
    Category.assoc, ← Category.assoc, T.right_unit]
  exact Category.id_comp _

/-- Every algebra for a separable monad is a retract of the free algebra
on its underlying object. -/
def freeRetract : Retract R (T.free.obj R.A) where
  i := { f := s.liftMap R, h := s.lift_linear R }
  r := { f := R.a, h := R.assoc.symm }
  retract := by
    ext
    change (T.η.app R.A ≫ s.sectionMap.app R.A ≫ T.map R.a) ≫ R.a = 𝟙 R.A
    rw [Category.assoc, Category.assoc, ← R.assoc, ← Category.assoc (s.sectionMap.app _),
      s.section_mul, Category.id_comp, R.unit]

end MonadSeparation
end CatLib
