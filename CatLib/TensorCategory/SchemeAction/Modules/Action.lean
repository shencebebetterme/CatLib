/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:13:30 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Modules.Pentagon
public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Monoidal.Opposite

/-! # The module action in covector coordinates -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace SchemeAction
open Bimonad.Induced Functor.OplaxMonoidal
variable {k : Type u} [Field k] {D : Type*} [Category* D] [TensorCategory k D]
  {T : Monad D} [IsBimonad T]
local notation "K" => T.obj (𝟙_ D)
local notation "U" => 𝟙_ D
local notation "F" => T.toFunctor
open scoped TensorProduct
variable {H : Type u} [Ring H] [HopfAlgebra k H]
variable {V W : FiniteModuleRep k H} (s : Family k H T)
namespace Family
open FiniteModuleRep Preadditive
variable {X Y : D}

variable [FiniteAbelianCategory k D]

theorem assoc_hom {A B : FiniteModuleRep k H} (f : A ⟶ V) (g : B ⟶ W) (i : X ⟶ Y) :
    s.map (f ⊗ₘ g) i ≫ (s.distributor A B Y).hom =
      (s.distributor V W X).hom ≫ s.map f (s.map g i) := by
  rw [← cancel_epi (s.distributor V W X).inv,← assoc,assoc_natural,
    assoc,Iso.inv_hom_id,comp_id,Iso.inv_hom_id_assoc]

theorem pentagon_hom (A B C : FiniteModuleRep k H) (X : D) :
    s.map (α_ A B C).inv (𝟙 X) ≫ (s.distributor A (B ⊗ C) X).hom ≫
      s.map (𝟙 A) (s.distributor B C X).hom =
    (s.distributor (A ⊗ B) C X).hom ≫ (s.distributor A B (s.act C X)).hom := by
  have e := congrArg (fun f => f ≫ (s.distributor A (B ⊗ C) X).hom ≫
    s.map (𝟙 A) (s.distributor B C X).hom) (s.pentagon A B C X)
  simp only [assoc,Iso.inv_hom_id_assoc,s.compose,id_comp,Iso.inv_hom_id,s.map_id] at e
  exact (Iso.inv_comp_eq _).mp ((Iso.inv_comp_eq _).mp e) |>.trans (by rw [comp_id])

@[instance_reducible] def action : MonoidalLeftAction (FiniteModuleRep k H)ᵒᵖ D where
  actionObj A := s.act A.unop
  actionHomLeft f X := s.map f.unop (𝟙 X)
  actionHomRight A {_ _} g := s.map (𝟙 A.unop) g
  actionHom f g := s.map f.unop g
  actionAssocIso A B := s.distributor A.unop B.unop
  actionUnitIso := s.unitor
  actionHom_def f g := by rw [s.compose,id_comp,id_comp]
  actionHomRight_id A X := s.map_id A.unop X
  id_actionHomLeft A X := s.map_id A.unop X
  actionHom_comp f g i j := (s.compose f.unop g.unop i j).symm
  actionAssocIso_hom_naturality f g i := s.assoc_hom f.unop g.unop i
  actionUnitIso_hom_naturality {X Y} f := by
    change (s.unitor X).hom ≫ f = s.map (𝟙 (𝟙_ (FiniteModuleRep k H))) f ≫ (s.unitor Y).hom
    rw [← cancel_epi (s.unitor X).inv,Iso.inv_hom_id_assoc,← assoc,
      s.unit_natural,assoc,Iso.inv_hom_id,comp_id]
  whiskerLeft_actionHomLeft A {B C} f X := by
    have e := s.assoc_hom (𝟙 A.unop) f.unop (𝟙 X)
    rw [← assoc,Iso.eq_comp_inv]
    exact e
  whiskerRight_actionHomLeft {A B} C f X := by
    have e := s.assoc_hom f.unop (𝟙 C.unop) (𝟙 X)
    rw [s.map_id] at e
    rw [← assoc,Iso.eq_comp_inv]
    exact e
  associator_actionHom A B C X := s.pentagon_hom A.unop B.unop C.unop X
  leftUnitor_actionHom A X := by
    rw [← Iso.inv_comp_eq]
    exact s.left_triangle A.unop X
  rightUnitor_actionHom A X := by
    rw [← Iso.inv_comp_eq]
    exact s.right_triangle A.unop X

end Family
end SchemeAction
end CatLib