/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:42:30 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.DoubleModules

/-! # The double comparison on the free central object -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
namespace Augmented.Central
variable {A : Augmented C} [BraidedCategory C] (c : A.Central)
variable [RigidCategory C] [RigidCategory A.T.Algebra] (P : HopfDouble.Relative A.T.forget)
open scoped HopfDouble.Centralizer
local notation "D" => HopfDouble.Relative.double P
local notation "F" => Functor.comp (Monad.free (Augmented.T A)) (HopfDouble.Centralizer.free (HopfDouble.Relative.lifted P))

def arrow (X : C) :
    (F).obj X ⟶ c.sectionObj X ⊗ (F).obj (𝟙_ C) :=
  (P.doubleAdjunction.homEquiv _ _).symm ((ρ_ X).inv ≫ X ◁ (D).η.app (𝟙_ C))

theorem arrow_unit (X : C) :
    (D).η.app X ≫ (c.arrow P X).f.f = (ρ_ X).inv ≫ X ◁ (D).η.app (𝟙_ C) :=
  (P.doubleAdjunction.homEquiv _ _).apply_symm_apply _

def moduleArrow (X : C) :
    (D).free.obj X ⟶ (c.augmentation P).trivial X ⊗ (D).free.obj (𝟙_ C) where
  f := (c.arrow P X).f.f
  h := by
    have e := (P.comparison.map (c.arrow P X)).h
    rw [product_action] at e
    exact e

theorem comparison_eq (X : C) :
    (c.comparison P).i.hom.app X = (c.arrow P X).f.f := by
  have h : (c.augmentation P).v X = c.moduleArrow P X :=
    free_ext (((c.augmentation P).v_unit X).trans (c.arrow_unit P X).symm)
  exact congrArg Monad.Algebra.Hom.f h

theorem first (X : C) :
    P.unit (A.T.obj X) ≫ (c.arrow P X).f.f =
      (A.a.v X).f ≫ X ◁ P.unit (A.T.obj (𝟙_ C)) := by
  let i (Y : C) := P.lifted.rel.monad.η.app (A.T.free.obj Y)
  suffices i X ≫ (c.arrow P X).f =
      A.a.v X ≫ A.a.trivial X ◁ i (𝟙_ C) from congrArg Monad.Algebra.Hom.f this
  apply free_ext
  change A.T.η.app X ≫ P.unit (A.T.obj X) ≫ (c.arrow P X).f.f =
      A.T.η.app X ≫ (A.a.v X).f ≫ X ◁ P.unit (A.T.obj (𝟙_ C))
  rw [← assoc,← P.double_unit,c.arrow_unit,P.double_unit]
  erw [A.a.v_unit_assoc,whiskerLeft_comp]
  rfl

theorem arrow_cross (X : C) (M : A.T.Algebra) :
    (c.arrow P X).f.f ▷ M.A ≫ (α_ X ((D).obj (𝟙_ C)) M.A).hom ≫
        X ◁ P.crossing (A.T.obj (𝟙_ C)) M ≫ (α_ _ _ _).inv ≫
        (β_ X M.A).hom ▷ (D).obj (𝟙_ C) ≫ (α_ _ _ _).hom =
      P.crossing (A.T.obj X) M ≫ M.A ◁ (c.arrow P X).f.f := by
  have h := congrArg A.T.forget.map ((c.arrow P X).comm M)
  rw [Center.tensor_β] at h
  erw [← P.upstairs_crossing (A.T.free.obj X) M,← P.upstairs_crossing (A.T.free.obj (𝟙_ C)) M]
  exact h

theorem comparison_part (X : C) (M : A.T.Algebra) :
    (P (A.T.obj X)).part.app M ≫ M.A ◁ (c.comparison P).i.hom.app X =
      (A.a.v X).f ▷ M.A ≫ (α_ X (A.T.obj (𝟙_ C)) M.A).hom ≫
        X ◁ (P (A.T.obj (𝟙_ C))).part.app M ≫ (α_ _ _ _).inv ≫
        (β_ X M.A).hom ▷ (D).obj (𝟙_ C) ≫ (α_ _ _ _).hom := by
  rw [comparison_eq,← P.unit_crossing,assoc]
  erw [← arrow_cross,← comp_whiskerRight_assoc,first,comp_whiskerRight,assoc,
    associator_naturality_middle_assoc,← whiskerLeft_comp_assoc,P.unit_crossing]
  rfl

end Augmented.Central
end CatLib.Bimonad
