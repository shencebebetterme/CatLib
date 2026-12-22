/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:52:58 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Recognition.Datum
public import CatLib.TensorCategory.SchemeAction.Transport

/-! # Identifying the free functor from an equivariant lift -/
@[expose] public section
noncomputable section
namespace CatLib.SchemeAction
open CategoryTheory MonoidalCategory Category Limits
open scoped TensorProduct
open FiniteModuleRep Family
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace Recognition
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  {V W : FiniteModuleRep k H}
local notation "A" => cofree k H
local notation "c" => cofreeCounit k H
open MonoidalLeftAction Bimonad.Cross Functor.OplaxMonoidal
open scoped MonoidalLeftAction
attribute [local instance] algebra
variable {C D : Type*} [Category.{u} C] [Category.{u} D]
  [TensorCategory k D] [MonoidalLeftAction (FiniteModuleRep k H) D]
  {F : C ⥤ D} {L : D ⥤ C}
local notation "M" => leftActionMonad D (cofree k H)

/-- A lift on the given underlying functor. A comparison over D can always
be written this way by transporting the structures across its underlying iso. -/
structure Lift (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H]
    {C D : Type*} [Category.{u} C] [Category.{u} D] [TensorCategory k D]
    [MonoidalLeftAction (FiniteModuleRep k H) D] (F : C ⥤ D) where
  obj (X : C) : Datum k H (F.obj X)
  map {X Y : C} (f : X ⟶ Y) (V : FiniteModuleRep k H) (p : Module.Dual k V.V) :
    V ⊴ₗ F.map f ≫ (obj Y).α V p = (obj X).α V p ≫ F.map f

namespace Lift
variable (r : Lift k H F)

abbrev component (X : C) : (M).obj (F.obj X) ⟶ F.obj X := (r.obj X).α (A) (c)

def comparison : C ⥤ (M).Algebra where
  obj X := (r.obj X).model
  map f := ⟨F.map f,r.map f (A) (c)⟩

def overIso : F ≅ r.comparison ⋙ (M).forget := Iso.refl _

variable (a : L ⊣ F)

/-- The canonical map from the action on X to the underlying free object. -/
def free : (M).toFunctor ⟶ a.toMonad.toFunctor :=
  (monadToFunctor D).map (monadMap a (M).adj r.comparison r.overIso)

instance [r.comparison.IsEquivalence] : IsIso (r.free a) := by
  unfold free
  infer_instance

theorem free_app (X : D) :
    (r.free a).app X = (M).map (a.unit.app X) ≫ r.component (L.obj X) := by
  change transform a (M).adj r.comparison r.overIso X = _
  unfold transform mate
  rw [Adjunction.homEquiv_counit]
  change ((M).map (a.unit.app X ≫ 𝟙 _) ≫ (M).map (𝟙 (F.obj (L.obj X))) ≫ r.component (L.obj X)) ≫ 𝟙 _ = _
  rw [comp_id,comp_id]
  exact congrArg ((M).map (a.unit.app X) ≫ ·)
    (((M).map_id (F.obj (L.obj X)) =≫ _).trans (id_comp _))

@[reassoc] theorem component_natural {X Y : C} (f : X ⟶ Y) :
    r.component X ≫ F.map f = (M).map (F.map f) ≫ r.component Y :=
  (r.map f (A) (c)).symm

end Lift

end Recognition
end CatLib.SchemeAction