/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:22:19 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Fibre.Hopf
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-! # Restricting a bimonad to a full subcategory containing all its modules -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Fibre
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory
universe u v

namespace Cut
open ObjectProperty
variable {D : Type*} [Category* D] {P : ObjectProperty D} {T : Monad D}
    (h : ∀ M : T.Algebra, P M.A)


def restrict : Monad P.FullSubcategory where
  obj X := ⟨T.obj X.obj,h (T.free.obj X.obj)⟩
  map f := homMk (T.map f.hom)
  map_id X := P.ι.map_injective (T.map_id X.obj)
  map_comp f g := P.ι.map_injective (T.map_comp f.hom g.hom)
  η := { app X := homMk (T.η.app X.obj)
         naturality _ _ f := P.ι.map_injective (T.unit_naturality D f.hom) }
  μ := { app X := homMk (T.μ.app X.obj)
         naturality _ _ f := P.ι.map_injective (T.mu_naturality D f.hom) }
  left_unit X := P.ι.map_injective (T.left_unit X.obj)
  right_unit X := P.ι.map_injective (T.right_unit X.obj)
  assoc X := P.ι.map_injective (T.assoc X.obj)

def extend : (restrict h).Algebra ⥤ T.Algebra where
  obj M := ⟨M.A.obj,M.a.hom,congrArg (P.ι.map) M.unit,congrArg (P.ι.map) M.assoc⟩
  map f := ⟨f.f.hom,congrArg (P.ι.map) f.h⟩

def cut : T.Algebra ⥤ (restrict h).Algebra where
  obj M := ⟨⟨M.A,h M⟩,homMk M.a,P.ι.map_injective M.unit,P.ι.map_injective M.assoc⟩
  map f := ⟨homMk f.f,P.ι.map_injective f.h⟩

def equivalence : (restrict h).Algebra ≌ T.Algebra where
  functor := extend h
  inverse := cut h
  unitIso := Iso.refl _
  counitIso := Iso.refl _

theorem strict : extend h ⋙ cut h = 𝟭 _ ∧ cut h ⋙ extend h = 𝟭 _ := ⟨rfl,rfl⟩

variable [MonoidalCategory D] [P.IsMonoidal] [IsBimonad T]
open Functor.OplaxMonoidal

instance bimonad : IsBimonad (restrict h) where
  η := homMk (η T.toFunctor)
  δ X Y := homMk (δ T.toFunctor X.obj Y.obj)
  δ_natural_left f X := P.ι.map_injective (δ_natural_left T.toFunctor f.hom X.obj)
  δ_natural_right X f := P.ι.map_injective (δ_natural_right T.toFunctor X.obj f.hom)
  oplax_associativity X Y Z := P.ι.map_injective (oplax_associativity T.toFunctor X.obj Y.obj Z.obj)
  oplax_left_unitality X := P.ι.map_injective (oplax_left_unitality T.toFunctor X.obj)
  oplax_right_unitality X := P.ι.map_injective (oplax_right_unitality T.toFunctor X.obj)
  unit_tensor X Y := P.ι.map_injective (IsBimonad.unit_tensor (T := T) X.obj Y.obj)
  unit_one := P.ι.map_injective (IsBimonad.unit_one (T := T))
  mul_tensor X Y := P.ι.map_injective (IsBimonad.mul_tensor (T := T) X.obj Y.obj)
  mul_one := P.ι.map_injective (IsBimonad.mul_one (T := T))

theorem hopf (l : LeftFusionInvertible T) (r : RightFusionInvertible T) :
    LeftFusionInvertible (restrict h) ∧ RightFusionInvertible (restrict h) := by
  constructor
  · intro X Y
    let : IsIso (P.ι.map (leftFusion (restrict h) X Y)) := l X.obj Y.obj
    exact isIso_of_reflects_iso _ P.ι
  · intro X Y
    let : IsIso (P.ι.map (rightFusion (restrict h) X Y)) := r X.obj Y.obj
    exact isIso_of_reflects_iso _ P.ι

end Cut
end CatLib.Bimonad.Fibre
