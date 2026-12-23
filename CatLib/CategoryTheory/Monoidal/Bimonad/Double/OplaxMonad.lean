/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:01:08 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.OplaxCrossing

/-! # The monad of a centralizable opmonoidal endofunctor -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Centralizer
variable {T : C ⥤ C} (P : Centralizer T) [T.OplaxMonoidal]
open Functor.OplaxMonoidal
variable (X : C)
local notation "Z" => Universal.obj (P X)

def unit : X ⟶ Z :=
  (ρ_ X).inv ≫ (P X).part.app (𝟙_ C) ≫ η T ▷ Z ≫ (λ_ _).hom

@[reassoc]
theorem unit_natural {Y : C} (f : X ⟶ Y) : P.unit X ≫ P.map f = f ≫ P.unit Y := by
  rw [unit,unit,assoc,assoc,assoc,← leftUnitor_naturality,← whisker_exchange_assoc,
    P.natural_assoc,rightUnitor_inv_naturality_assoc]

theorem split_right (A : C) :
    split T A (𝟙_ C) X ≫ T.obj A ◁ (η T ▷ X ≫ (λ_ X).hom) = T.map (ρ_ A).hom ▷ X := by
  rw [split,whiskerLeft_comp,assoc,← associator_naturality_middle_assoc,triangle,
    ← comp_whiskerRight,← comp_whiskerRight,Functor.OplaxMonoidal.right_unitality_hom]

theorem split_left (A : C) :
    split T (𝟙_ C) A X ≫ η T ▷ (T.obj A ⊗ X) ≫ (λ_ _).hom = T.map (λ_ A).hom ▷ X := by
  rw [split,assoc,← associator_naturality_left_assoc,← comp_whiskerRight_assoc,
    ← Functor.OplaxMonoidal.left_unitality_hom,comp_whiskerRight,comp_whiskerRight]
  monoidal

variable [RightRigidCategory C]

theorem crossing_unit :
    P.crossing X (𝟙_ C) ≫ η T ▷ Z ≫ (λ_ Z).hom = (ρ_ Z).hom := by
  apply P.tensor_ext X
  intro A
  rw [whiskerLeft_comp,P.cross_assoc,split_right,← P.part_nat]
  monoidal

@[reassoc]
theorem unit_crossing (A : C) :
    P.unit X ▷ A ≫ P.crossing X A = (P X).part.app A := by
  calc
    _ = (ρ_ X).inv ▷ A ≫ (P X).part.app (𝟙_ C) ▷ A ≫ (α_ _ _ _).hom ≫
          T.obj (𝟙_ C) ◁ P.crossing X A ≫ η T ▷ (T.obj A ⊗ Z) ≫ (λ_ _).hom := by
      rw [whisker_exchange_assoc,unit]
      monoidal
    _ = _ := by
      rw [P.cross_assoc,split_left,← P.part_nat]
      monoidal

theorem map_crossing {Y : C} (f : X ⟶ Y) (B : C) :
    P.map f ▷ B ≫ P.crossing Y B = P.crossing X B ≫ T.obj B ◁ P.map f := by
  apply P.tensor_ext X
  intro A
  rw [whiskerLeft_comp,whiskerLeft_comp,← associator_naturality_middle_assoc,
    ← comp_whiskerRight_assoc,P.natural,comp_whiskerRight,assoc,P.cross,
    P.cross_assoc]
  unfold split
  rw [assoc,← associator_naturality_right,← whisker_exchange_assoc,P.natural_assoc]
  monoidal

def mul : (P Z).obj ⟶ Z := (P Z).desc (P.freeFamily X)

@[reassoc]
theorem mul_spec (A : C) :
    (P Z).part.app A ≫ T.obj A ◁ P.mul X = P.crossing X A := (P Z).fac _ A

@[reassoc]
theorem mul_natural {Y : C} (f : X ⟶ Y) :
    P.map (P.map f) ≫ P.mul Y = P.mul X ≫ P.map f := by
  apply (P Z).hom_ext
  intro A
  rw [whiskerLeft_comp,whiskerLeft_comp,P.natural_assoc,P.mul_spec,P.mul_spec_assoc,
    P.map_crossing]

theorem mul_unit : P.unit Z ≫ P.mul X = 𝟙 _ := by
  rw [unit,assoc,assoc,assoc,← leftUnitor_naturality,← whisker_exchange_assoc,
    P.mul_spec_assoc,P.crossing_unit,Iso.inv_hom_id]

theorem mul_map_unit : P.map (P.unit X) ≫ P.mul X = 𝟙 _ := by
  apply (P X).hom_ext
  intro A
  rw [whiskerLeft_comp,P.natural_assoc,P.mul_spec,P.unit_crossing]
  simp

omit [RightRigidCategory C] in
def TensorLaw (p : Family (tensorLeft X) T X) : Prop :=
  ∀ A B, (α_ X A B).hom ≫ p.app (A ⊗ B) ≫ split T A B X =
    p.app A ▷ B ≫ (α_ _ _ _).hom ≫ T.obj A ◁ p.app B

theorem action_tensor_iff (r : Z ⟶ X) :
    P.mul X ≫ r = P.map r ≫ r ↔ TensorLaw X ((P X).part.post r) := by
  have e (B : C) : P.crossing X B ≫ T.obj B ◁ r = r ▷ B ≫ ((P X).part.post r).app B ↔
      ∀ A, (α_ X A B).hom ≫ ((P X).part.post r).app (A ⊗ B) ≫ split T A B X =
        ((P X).part.post r).app A ▷ B ≫ (α_ _ _ _).hom ≫ T.obj A ◁ ((P X).part.post r).app B := by
    have t (A : C) :
        (P X).part.app A ▷ B ≫ (α_ _ _ _).hom ≫ T.obj A ◁ (P.crossing X B ≫ T.obj B ◁ r) =
        (α_ X A B).hom ≫ ((P X).part.post r).app (A ⊗ B) ≫ split T A B X := by
      rw [whiskerLeft_comp,P.cross_assoc,Family.post_app,split,split,assoc,assoc,
        ← associator_naturality_right,← whisker_exchange_assoc]
    have u (A : C) :
        (P X).part.app A ▷ B ≫ (α_ _ _ _).hom ≫ T.obj A ◁ (r ▷ B ≫ ((P X).part.post r).app B) =
        ((P X).part.post r).app A ▷ B ≫ (α_ _ _ _).hom ≫ T.obj A ◁ ((P X).part.post r).app B := by
      rw [whiskerLeft_comp,← associator_naturality_middle_assoc,← comp_whiskerRight_assoc,
        Family.post_app,Family.post_app]
    constructor
    · intro h A
      rw [← t,← u,h]
    · intro h
      apply P.tensor_ext X
      intro A
      rw [t,u,h]
  constructor
  · intro h A B
    apply (e B).mp _ A
    have g := congrArg (fun f => (P Z).part.app B ≫ T.obj B ◁ f) h
    rw [whiskerLeft_comp,whiskerLeft_comp,P.mul_spec_assoc,P.natural_assoc] at g
    exact g
  · intro h
    apply (P Z).hom_ext
    intro B
    rw [whiskerLeft_comp,whiskerLeft_comp,P.mul_spec_assoc,P.natural_assoc]
    exact (e B).mpr fun A => h A B

theorem mul_assoc : P.mul Z ≫ P.mul X = P.map (P.mul X) ≫ P.mul X := by
  apply (P.action_tensor_iff Z _).mpr
  intro A B
  simp only [Family.post_app,P.mul_spec,P.crossing_tensor]

def oplaxMonad : Monad C where
  toFunctor := P.functor
  η := { app := P.unit, naturality X _ f := (P.unit_natural X f).symm }
  μ := { app := fun X => P.mul X, naturality X _ f := P.mul_natural X f }
  left_unit := fun X => P.mul_unit X
  right_unit := fun X => P.mul_map_unit X
  assoc := fun X => (P.mul_assoc X).symm

end Centralizer
end CatLib.HopfDouble
