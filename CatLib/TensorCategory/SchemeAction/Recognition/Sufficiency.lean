/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:59:54 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Recognition.Comparison

/-! # The ordinary equivariant lift of the original functor -/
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
open scoped MonoidalLeftAction Bimonad
attribute [local instance] algebra
variable {D : Type*} [Category.{u} D] [TensorCategory k D] [FiniteAbelianCategory k D]
  {C : Type*} [Category.{u} C] [MonoidalCategory C]
  {F : C ⥤ D} [F.Monoidal] {L : D ⥤ C} (a : L ⊣ F)
  [L.OplaxMonoidal] [a.IsMonoidal] (s : Family k H a.toMonad)
local notation "M" => leftActionMonad D (cofree k H)

def lift :
    letI := s.onModules
    Lift k H F := by
  let := s.onModules
  refine {
    obj X := {
      α := (s.structureOf ((Monad.comparison a).obj X)).α
      natural := (s.structureOf ((Monad.comparison a).obj X)).natural
      unit := (s.structureOf ((Monad.comparison a).obj X)).unit
      mul := (s.structureOf ((Monad.comparison a).obj X)).mul }
    map := fun {X Y} f => (s.maps ((Monad.comparison a).obj X)
      ((Monad.comparison a).obj Y) (F.map f)).mpr ((Monad.comparison a).map f).h }

theorem effective [(Monad.comparison a).IsEquivalence] :
    letI := s.onModules
    (lift a s).comparison.IsEquivalence := by
  let := s.onModules
  exact inferInstanceAs (Monad.comparison a ⋙
    (Monad.algebraEquivOfIsoMonads (recovered s)).inverse).IsEquivalence

theorem component (X : C) :
    letI := s.onModules
    (lift a s).component X = (s.atCofree _).hom ≫ F.map (a.counit.app X) := by
  let := s.onModules
  rw [s.cofree_eval]
  rfl

theorem preserves :
    letI := s.onModules
    Preserves (lift a s) (tests s) := by
  let := s.onModules
  constructor
  · have h := (Bimonad.comparisonUnit a).inv.h
    change a.toMonad.map (η F) ≫ η a.toMonad.toFunctor =
      F.map (a.counit.app (𝟙_ C)) ≫ η F at h
    rw [component,assoc,← h]
    change _ = s.shiftMap (A) (η F) ≫ s.evaluate (A) _ (c) ≫ η a.toMonad.toFunctor
    rw [← s.cofree_eval,cofree_natural_assoc]
  · intro X Y
    have h := (Bimonad.comparisonTensor a X Y).inv.h
    change a.toMonad.map (δ F X Y) ≫ δ a.toMonad.toFunctor (F.obj X) (F.obj Y) ≫
      (F.map (a.counit.app X) ⊗ₘ F.map (a.counit.app Y)) =
      F.map (a.counit.app (X ⊗ Y)) ≫ δ F X Y at h
    rw [component,assoc,← h,component,component,← tensorHom_comp_tensorHom]
    change _ = s.shiftMap (A) (δ F X Y) ≫ delta s _ _ ≫ _ ≫ _
    rw [delta_eval_assoc,cofree_natural_assoc]

end Recognition
end CatLib.SchemeAction