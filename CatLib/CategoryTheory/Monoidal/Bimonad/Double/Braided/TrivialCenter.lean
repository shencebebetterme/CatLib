/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:12:03 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Central
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Strict

/-! # Trivial modules in the center of a module category -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
namespace Augmented
variable (A : Augmented C)
variable [BraidedCategory C]
open Functor.OplaxMonoidal
variable (c : A.Central)
namespace Central
variable {A}

def sectionObj (X : C) : Center A.T.Algebra :=
  ⟨A.a.trivial X,{
    β M := Monad.Algebra.isoMk (β_ X M.A) (c X M)
    monoidal M N := Monad.Algebra.Hom.ext (braiding_tensor_right_hom X M.A N.A)
    naturality f := Monad.Algebra.Hom.ext (braiding_naturality_right X f.f) }⟩

def sectionMap {X Y : C} (f : X ⟶ Y) : c.sectionObj X ⟶ c.sectionObj Y :=
  ⟨A.a.map f,fun M => Monad.Algebra.Hom.ext (braiding_naturality_left f M.A)⟩

def sectionPair (X Y : C) : c.sectionObj (X ⊗ Y) ⟶ c.sectionObj X ⊗ c.sectionObj Y :=
  ⟨(A.a.pair X Y).hom,fun M => by
    apply Monad.Algebra.Hom.ext
    change 𝟙 (X ⊗ Y) ▷ M.A ≫ _ = (β_ (X ⊗ Y) M.A).hom ≫ M.A ◁ 𝟙 (X ⊗ Y)
    rw [id_whiskerRight,id_comp,whiskerLeft_id,comp_id,braiding_tensor_left_hom]
    rfl⟩

def sectionUnit : c.sectionObj (𝟙_ C) ⟶ 𝟙_ (Center A.T.Algebra) :=
  ⟨A.a.unitIso.hom,fun M => by
    apply Monad.Algebra.Hom.ext
    change 𝟙 (𝟙_ C) ▷ M.A ≫ _ = (β_ (𝟙_ C) M.A).hom ≫ M.A ◁ 𝟙 (𝟙_ C)
    rw [id_whiskerRight,id_comp,whiskerLeft_id,comp_id,braiding_tensorUnit_left]
    rfl⟩

variable [RigidCategory C] [RigidCategory A.T.Algebra] (P : HopfDouble.Relative A.T.forget)
open scoped HopfDouble.Centralizer
open Functor.LaxMonoidal

omit [BraidedCategory C] in
theorem product_action (M N : Center A.T.Algebra) :
    (P.comparison.obj (M ⊗ N)).a = (P.comparison.obj M ⊗ P.comparison.obj N).a := by
  have e := (μ P.comparison M N).h
  erw [P.strict_tensor,P.double.map_id,id_comp,comp_id] at e
  exact e

omit [BraidedCategory C] in
theorem unit_action :
    (P.comparison.obj (𝟙_ (Center A.T.Algebra))).a = η P.double.toFunctor := by
  have e := (Functor.LaxMonoidal.ε P.comparison).h
  erw [P.strict_unit,P.double.map_id,id_comp,comp_id] at e
  exact e

def augmentation : Augmentation P.double where
  e := {
    app X := (P.comparison.obj (c.sectionObj X)).a
    naturality X Y f := (P.comparison.map (c.sectionMap f)).h }
  unit X := (P.comparison.obj (c.sectionObj X)).unit
  mul X := (P.comparison.obj (c.sectionObj X)).assoc
  tensor X Y := by
    have e := (P.comparison.map (c.sectionPair X Y)).h
    change P.double.map (𝟙 (X ⊗ Y)) ≫ _ = _ ≫ 𝟙 (X ⊗ Y) at e
    rw [P.double.map_id,id_comp,comp_id,product_action] at e
    exact e
  one := by
    have e := (P.comparison.map c.sectionUnit).h
    change P.double.map (𝟙 (𝟙_ C)) ≫ _ = _ ≫ 𝟙 (𝟙_ C) at e
    rw [P.double.map_id,id_comp,comp_id,unit_action] at e
    exact e.symm

def double : Augmented C := ⟨P.double,c.augmentation P⟩

theorem double_central : (c.double P).Central := by
  intro X N
  obtain ⟨M,rfl⟩ := P.comparison_surjective N
  have e := (P.comparison.map (β_ (c.sectionObj X) M).hom).h
  rw [product_action,product_action] at e
  exact e

theorem double_regular : regular C (c.double P) :=
  (c.augmentation P).regular ((left_unary_iff P.double).mp P.double_hopf.1 _)

def algebra : @CentralBialg C _ (tensorReversal C) :=
  (c.double P).onRight (c.double_regular P) ((c.double_central P).mirror _)

theorem standard : RightAlgebra.Standard (c.algebra P) :=
  (c.double P).onRight_standard (c.double_regular P) ((c.double_central P).mirror _)

theorem isHopf : @CentralBialg.IsHopf C _ (tensorReversal C) (c.algebra P) :=
  (c.double P).onRight_hopf (c.double_regular P) ((c.double_central P).mirror _)
    ((left_unary_iff P.double).mp P.double_hopf.1)
    ((right_unary_iff P.double).mp P.double_hopf.2)

end Central
end Augmented
end CatLib.Bimonad
