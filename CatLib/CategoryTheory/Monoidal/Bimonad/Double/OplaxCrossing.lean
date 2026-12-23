/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 16:59:59 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Iteration

/-! # The free crossing for an opmonoidal endofunctor -/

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

variable (T) in
def split (A B X : C) : T.obj (A ⊗ B) ⊗ X ⟶ T.obj A ⊗ T.obj B ⊗ X :=
  δ T A B ▷ X ≫ (α_ _ _ _).hom

def joined (B : C) : Family (tensorLeft X ⋙ tensorRight B) T (T.obj B ⊗ Z) where
  app A := (α_ _ _ _).hom ≫ (P X).part.app (A ⊗ B) ≫ split T A B Z
  naturality A A' f := by
    change (X ◁ f) ▷ B ≫ _ = (_ ≫ _ ≫ _) ≫ T.map f ▷ _
    rw [associator_naturality_middle_assoc,P.part_nat_assoc,split,split,
      ← comp_whiskerRight_assoc,← δ_natural_left,comp_whiskerRight,assoc,
      associator_naturality_left,assoc,assoc,assoc]

variable [RightRigidCategory C]

def crossing (B : C) : Z ⊗ B ⟶ T.obj B ⊗ Z :=
  ((P X).tensor B).desc (P.joined X B)

@[reassoc]
theorem cross (A B : C) :
    (P X).part.app A ▷ B ≫ (α_ _ _ _).hom ≫ T.obj A ◁ P.crossing X B =
      (α_ _ _ _).hom ≫ (P X).part.app (A ⊗ B) ≫ split T A B Z :=
  (assoc _ _ _).symm.trans (((P X).tensor B).fac (P.joined X B) A)

def freeFamily : Family (tensorLeft Z) T Z where
  app := P.crossing X
  naturality A B f := by
    apply P.tensor_ext X
    intro V
    change _ ≫ _ ≫ _ ◁ (Z ◁ f ≫ _) = _ ≫ _ ≫ _ ◁ (_ ≫ T.map f ▷ Z)
    rw [whiskerLeft_comp,whiskerLeft_comp,← associator_naturality_right_assoc]
    erw [← whisker_exchange_assoc,P.cross,P.cross_assoc,associator_naturality_right_assoc,
      P.part_nat_assoc,split,split,← comp_whiskerRight_assoc,← δ_natural_right,
      comp_whiskerRight,assoc,associator_naturality_middle,assoc]

omit [RightRigidCategory C] in
@[reassoc]
theorem mixed (A B : C) {V W R : C} (f : V ⊗ W ⟶ R) :
    split T A B V ▷ W ≫ (α_ _ _ _).hom ≫ T.obj A ◁ (α_ _ _ _).hom ≫
      T.obj A ◁ T.obj B ◁ f =
    (α_ _ _ _).hom ≫ T.obj (A ⊗ B) ◁ f ≫ split T A B R := by
  rw [split,split,comp_whiskerRight,assoc,whisker_exchange_assoc]
  monoidal

omit [RightRigidCategory C] in
@[reassoc]
theorem split_assoc (A B E : C) :
    T.map (α_ A B E).hom ▷ X ≫ split T A (B ⊗ E) X ≫ T.obj A ◁ split T B E X =
      split T (A ⊗ B) E X ≫ split T A B (T.obj E ⊗ X) := by
  simp only [split,whiskerLeft_comp,← associator_naturality_middle_assoc,assoc,
    ← comp_whiskerRight_assoc,← Functor.OplaxMonoidal.associativity T]
  simp only [comp_whiskerRight]
  monoidal

theorem triple (A B E : C) :
    ((P X).part.app A ▷ B ≫ (α_ _ _ _).hom ≫ T.obj A ◁ P.crossing X B) ▷ E ≫
      (α_ _ _ _).hom ≫ T.obj A ◁ (α_ _ _ _).hom ≫ T.obj A ◁ T.obj B ◁ P.crossing X E =
    (α_ _ _ _).hom ≫ (α_ X A (B ⊗ E)).hom ≫
      (P X).part.app (A ⊗ B ⊗ E) ≫ split T A (B ⊗ E) Z ≫ T.obj A ◁ split T B E Z := by
  rw [P.cross,comp_whiskerRight,comp_whiskerRight,assoc,assoc,mixed,
    P.cross_assoc,← split_assoc,← P.part_nat_assoc]
  monoidal

theorem crossing_tensor (B E : C) :
    (α_ Z B E).hom ≫ P.crossing X (B ⊗ E) ≫ split T B E Z =
      P.crossing X B ▷ E ≫ (α_ _ _ _).hom ≫ T.obj B ◁ P.crossing X E := by
  apply (cancel_epi (α_ Z B E).inv).mp
  apply P.tensor_ext X
  intro A
  apply (cancel_epi (α_ (X ⊗ A) B E).hom).mp
  let ζ := (P X).part.app A
  change (α_ _ _ _).hom ≫ ζ ▷ _ ≫ _ ≫ _ = (α_ _ _ _).hom ≫ ζ ▷ _ ≫ _ ≫ _
  calc
    _ = (α_ (X ⊗ A) _ _).hom ≫ ζ ▷ (B ⊗ E) ≫
        (α_ _ _ _).hom ≫ T.obj A ◁ P.crossing X (B ⊗ E) ≫ T.obj A ◁ split T B E Z := by
      monoidal
    _ = _ := by
      dsimp only [ζ]
      rw [P.cross_assoc,← P.triple]
      monoidal

end Centralizer
end CatLib.HopfDouble
