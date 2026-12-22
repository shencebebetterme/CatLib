/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:55:33 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Recognition.Tests

/-! # Tensor and unit comparisons on the free object -/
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
variable {C D : Type*} [Category.{u} C] [Category.{u} D] [MonoidalCategory C]
  [TensorCategory k D] [MonoidalLeftAction (FiniteModuleRep k H) D]
  {F : C ⥤ D} [F.Monoidal] {L : D ⥤ C}
local notation "M" => leftActionMonad D (cofree k H)


/-- The unit and tensor maps of F are equivariant. Evaluation on the
cofree module at the counit already detects both equations. -/
structure Preserves (r : Lift k H F) (d : Tests k H D) : Prop where
  unit : r.component (𝟙_ C) ≫ η F = (M).map (η F) ≫ d.counit
  tensor (X Y : C) : r.component (X ⊗ Y) ≫ δ F X Y =
    (M).map (δ F X Y) ≫ d.pair (F.obj X) (F.obj Y) ≫ (r.component X ⊗ₘ r.component Y)

open scoped Bimonad
namespace Preserves
variable {r : Lift k H F} {d : Tests k H D} (m : Preserves r d) (a : L ⊣ F)

include m

theorem free_unit :
    letI := a.leftAdjointOplaxMonoidal
    (r.free a).app (𝟙_ D) ≫ η a.toMonad.toFunctor = d.counit := by
  let := a.leftAdjointOplaxMonoidal
  have e : a.unit.app (𝟙_ D) ≫ F.map (η L) ≫ η F = 𝟙 _ := IsBimonad.unit_one (T := a.toMonad)
  change _ ≫ F.map (η L) ≫ η F = _
  rw [r.free_app,assoc,r.component_natural_assoc,m.unit,← (M).map_comp_assoc,
    ← (M).map_comp_assoc,assoc,e,(M).map_id,id_comp]

theorem free_pair (X Y : D) :
    letI := a.leftAdjointOplaxMonoidal
    (r.free a).app (X ⊗ Y) ≫ δ a.toMonad.toFunctor X Y =
      d.pair X Y ≫ ((r.free a).app X ⊗ₘ (r.free a).app Y) := by
  let := a.leftAdjointOplaxMonoidal
  have e : a.unit.app (X ⊗ Y) ≫ F.map (δ L X Y) ≫ δ F _ _ =
      a.unit.app X ⊗ₘ a.unit.app Y := IsBimonad.unit_tensor (T := a.toMonad) X Y
  change _ ≫ F.map (δ L X Y) ≫ δ F _ _ = _
  rw [r.free_app,assoc,r.component_natural_assoc,m.tensor,← (M).map_comp_assoc,
    ← (M).map_comp_assoc,assoc,e,r.free_app,r.free_app,← tensorHom_comp_tensorHom]
  exact (reassoc_of% d.natural (a.unit.app X) (a.unit.app Y)) (r.component (L.obj X) ⊗ₘ r.component (L.obj Y))

end Preserves

end Recognition
end CatLib.SchemeAction