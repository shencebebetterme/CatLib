/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:09:45 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Unitary.Gray
public import CatLib.TwoCategory.Gray.Delooping
public import CatLib.TensorCategory.Unitary.Modular

/-! # Unitary braided fusion categories and their delooping

The tensor pseudofunctor of the braided delooping is dagger precisely
when the original braiding is unitary. In the opposite direction, a
unitary Gray tensor on a fusion 2-category produces a bundled unitary
braided fusion category of loops.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory
open scoped Bicategory

namespace Gray
open MonoidalCategory
set_option backward.isDefEq.respectTransparency false
/-- Interchange remains unitary after identifying the unit objects by
an equality and using the specified monoidal unit comparisons. -/
theorem unitCrossing {B : Type*} [Bicategory B] [∀ X Y : B, DaggerCategory (X ⟶ Y)]
    [DaggerBicategory B] {T : B × B ⥤ᵖ B} {I : B} (p : T.obj (I,I) = I)
    (U : Unital (tensorEnd T I ⋙ changeBase p)) (h : DaggerPseudofunctor T)
    (X Y : EndMonoidal I) (l : IsUnitaryIso (U.left.app X))
    (r : IsUnitaryIso (U.right.app Y)) : IsUnitaryIso (U.crossing X Y) := by
  have m := base_unitary p (interchange_unitary h X Y)
  rw [interchange_map] at m
  exact (l.tensor r).symm.trans (m.trans (r.tensor l))

namespace Braided

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [DaggerCategory C] [UnitaryMonoidalCategory C]

/-- Reflecting the middle exchange in the tensorator gives its inverse. -/
theorem tensor_dagger (h : ∀ X Y : C, IsUnitaryIso (β_ X Y)) (a b c d : C) :
    dagger (tensorδ a b c d) = tensorμ a b c d := by
  have assoc (X Y Z : C) : dagger (α_ X Y Z).hom = (α_ X Y Z).inv :=
    UnitaryMonoidalCategory.associator_unitary _ _ _
  have inv (X Y Z : C) : dagger (α_ X Y Z).inv = (α_ X Y Z).hom :=
    (UnitaryMonoidalCategory.associator_unitary _ _ _).symm
  have rev : dagger (β_ b c).inv = (β_ b c).hom := (h b c).symm
  simp only [tensorμ,tensorδ,DaggerCategory.dagger_comp,
    UnitaryMonoidalCategory.dagger_whiskerLeft,UnitaryMonoidalCategory.dagger_whiskerRight,
    assoc,inv,rev,Category.assoc]

/-- The two-variable tensor on the delooping preserves daggers and has
unitary compositor and unit comparison. -/
theorem unitary_tensor (h : ∀ X Y : C, IsUnitaryIso (β_ X Y)) :
    DaggerPseudofunctor (unitTensor C).tensor where
  map u := (UnitaryMonoidalCategory.tensor_dagger u.1 u.2).symm
  unit _ := UnitaryMonoidalCategory.leftUnitor_unitary (𝟙_ C)
  compIso f g := tensor_dagger h f.1 f.2 g.1 g.2

/-- Dagger compatibility of the delooping detects precisely unitary braidings. -/
theorem unitary_iff : DaggerPseudofunctor (unitTensor C).tensor ↔
    ∀ X Y : C, IsUnitaryIso (β_ X Y) := by
  refine ⟨fun h X Y => ?_,unitary_tensor⟩
  let I := MonoidalSingleObj.star C
  have l := UnitaryMonoidalCategory.leftUnitor_unitary X
  have r := UnitaryMonoidalCategory.rightUnitor_unitary Y
  rw [← crossing_eq C X Y]
  exact unitCrossing (T := (unitTensor C).tensor) (I := I) rfl (unitTensor C).unitors h X Y l r

/-- In particular this applies to every unitary modular tensor category. -/
theorem unitary_deloop (D : Type*) [Category* D] [UnitaryBraidedFusionCategory D] :
    DaggerPseudofunctor (unitTensor D).tensor :=
  unitary_tensor UnitaryBraidedFusionCategory.braiding_unitary

end Braided

namespace IsFusion
variable {B : Type*} [Bicategory B] [Bicategory.Strict B] [∀ X Y : B, Abelian (X ⟶ Y)]
  [∀ X Y : B, Linear ℂ (X ⟶ Y)] [∀ X Y : B, CStarCategory (X ⟶ Y)]
  [CStarBicategory B] {G : MonoidStructure B}

/-- The unitarity of the Gray interchange supplies the braiding axiom of
CatLib's unitary braided fusion category of loops. -/
@[instance_reducible] def unitaryBraidedOmega (h : IsFusion ℂ G)
    (d : DaggerPseudofunctor G.tensor) : UnitaryBraidedFusionCategory (EndMonoidal G.unit) := by
  let u := h.unitaryOmega
  let := G.braided
  exact {
    toBraidedFusionCategory := BraidedFusionCategory.ofExisting ℂ _
    cstar := u.cstar
    unitaryMonoidal := u.unitaryMonoidal
    braiding_unitary := G.braiding_unitary d }

end IsFusion
end Gray
end CatLib.TwoCategory
