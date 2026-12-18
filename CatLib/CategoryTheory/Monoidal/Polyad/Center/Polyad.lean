/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:29:28 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Center.Crossing
public import CatLib.CategoryTheory.Monoidal.Polyad.Comonoidal

/-! # The centralizer polyad of a graded category -/

@[expose] public section
noncomputable section
namespace CatLib.GradedCentralizer
open CategoryTheory MonoidalCategory Category HopfDouble
set_option backward.isDefEq.respectTransparency false
variable {G C : Type*} [Group G] [Category* C] [MonoidalCategory C]
    (S : GradedCentralizer G C) {g h k l m n : G} {A B E X Y Z : C}
variable [RightRigidCategory C]

def insertion : 𝟭 C ⟶ S.functor 1 where
  app X := S.unit X
  naturality {X Y} f := by
    change f ≫ S.unit Y = S.unit X ≫ (S.functor 1).map f
    rw [unit,unit,assoc,assoc,rightUnitor_inv_naturality_assoc,← leftUnitor_naturality,
      S.map_part_assoc,assoc]
    rfl

def mult (p : g * h = k) : S.functor h ⋙ S.functor g ⟶ S.functor k where
  app X := S.mul p X
  naturality {X Y} f := by
    apply S.ext
    intro A a
    dsimp only [Functor.comp_map]
    erw [whiskerLeft_comp,whiskerLeft_comp,S.map_part_assoc,assoc,S.part_mul,S.part_mul_assoc,
      S.cross_map]

theorem left (g : G) (X : C) :
    S.unit (S.obj g X) ≫ S.mul (one_mul g) X = 𝟙 _ := by
  rw [unit,assoc,assoc,← leftUnitor_naturality,S.part_mul_assoc,S.cross_one,empty]
  simp

theorem right (g : G) (X : C) :
    (S.functor g).map (S.unit X) ≫ S.mul (mul_one g) X = 𝟙 _ := by
  apply S.ext
  intro A a
  erw [whiskerLeft_comp,S.map_part_assoc,assoc,S.part_mul,S.unit_cross,whiskerLeft_id,comp_id]

theorem mul_assoc (p : h * g = l) (q : k * h = m) (r : m * g = n) (s : k * l = n) (X : C) :
    (S.functor k).map (S.mul p X) ≫ S.mul s X = S.mul q (S.obj g X) ≫ S.mul r X := by
  apply S.ext
  intro E e
  erw [whiskerLeft_comp,whiskerLeft_comp,S.map_part_assoc,assoc,S.part_mul,
    S.part_mul_assoc,S.mul_cross p q r s]

abbrev base (G : Type*) (C : Type*) (_ : SingleObj G) := C

def polyad : Polyad (base G C) where
  F g := S.functor g
  unit _ := S.insertion
  mul _ _ _ p := S.mult p
  left g := S.left g
  right g := S.right g
  assoc _ _ _ _ _ _ p q s t := S.mul_assoc q p t s

open Limits

instance polyadExact [HasReflexiveCoequalizers C] : S.polyad.Exact where
  has _ := inferInstanceAs (HasReflexiveCoequalizers C)
  preserves g := ⟨fun _ _ f d _ => inferInstanceAs (PreservesColimit (parallelPair f d) (S.functor g))⟩

end CatLib.GradedCentralizer
