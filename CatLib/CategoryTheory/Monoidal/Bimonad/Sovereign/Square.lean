/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:46:23 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.RMatrix.Ribbon
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.BimonadMap
public import CatLib.TensorCategory.RigidDetection
public import CatLib.TensorCategory.Pivotal.Trace

/-! # The square of the antipode as a monad automorphism -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Sovereign
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

open Opposite
open Functor.OplaxMonoidal
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual
variable {T : Monad C} [IsBimonad T]

open MonadAlgebras Element FusionCenter CategoryTheory.Adjunction
variable [RigidCategory C] (l : LeftAntipode T) (r : RightAntipode T) (p : PivotalStructure C)


def dd : T.Algebra ⥤ T.Algebra :=
  letI := preferred l r
  doubleDual T.Algebra

instance : (dd l r).IsEquivalence :=
  letI := preferred l r
  doubleDual_autoequivalence T.Algebra

def triangle : T.forget ≅ dd l r ⋙ T.forget :=
  NatIso.ofComponents (fun M => p.iso.app M.A) (fun f => p.iso.hom.naturality f.f)

def square : T ⟶ T :=
  (adjToMonadIso T).inv ≫ Cross.monadMap T.adj T.adj (dd l r) (triangle l r p) ≫
    (adjToMonadIso T).hom

instance : IsIso (square l r p) := by unfold square; infer_instance

theorem square_app (X : C) :
    (square l r p).app X = Cross.transform T.adj T.adj (dd l r) (triangle l r p) X :=
  (id_comp _).trans (comp_id _)

theorem action (M : T.Algebra) :
    (square l r p).app M.A ≫ M.a ≫ p.iso.hom.app M.A =
      T.map (p.iso.hom.app M.A) ≫ ((dd l r).obj M).a := by
  rw [square_app]
  have h := Cross.transform_action T.adj T.adj (dd l r) (triangle l r p) M
  change Cross.transform T.adj T.adj (dd l r) (triangle l r p) M.A ≫
      (T.map (𝟙 M.A) ≫ M.a) ≫ p.iso.hom.app M.A =
    T.map (p.iso.hom.app M.A) ≫ T.map (𝟙 _) ≫ ((dd l r).obj M).a at h
  erw [T.map_id,T.map_id,id_comp,id_comp] at h
  exact h

/-- Equation (48), expressed using the components of the left antipode. -/
theorem formula (X : C) :
    (square l r p).app X = T.map (p.iso.hom.app X) ≫ T.map ((l.app X)ᘁ) ≫
      l.app ((T.obj X)ᘁ) ≫ p.iso.inv.app (T.obj X) := by
  apply (cancel_mono (p.iso.hom.app (T.obj X))).mp
  have e := congrArg (fun f => T.map (T.η.app X) ≫ f) (action l r p (T.free.obj X))
  change T.map (T.η.app X) ≫ (square l r p).app (T.obj X) ≫ T.μ.app X ≫ p.iso.hom.app (T.obj X) =
    T.map (T.η.app X) ≫ T.map (p.iso.hom.app (T.obj X)) ≫
      T.map ((l.action (T.free.obj X))ᘁ) ≫ l.app ((T.obj X)ᘁ) at e
  have a : T.map (T.η.app X) ≫ (square l r p).app (T.obj X) =
      (square l r p).app X ≫ T.map (T.η.app X) :=
    (square l r p).naturality (T.η.app X)
  erw [← assoc,a,assoc,T.right_unit_assoc,← T.map_comp_assoc (T.η.app X),p.iso.hom.naturality (T.η.app X),
    T.map_comp,assoc (T.map (p.iso.hom.app X))] at e
  change _ = T.map (p.iso.hom.app X) ≫ T.map (((T.η.app X)ᘁ)ᘁ) ≫ _ at e
  erw [← T.map_comp_assoc _ ((l.action (T.free.obj X))ᘁ),← comp_rightAdjointMate,
    l.recover] at e
  erw [assoc (T.map (p.iso.hom.app X)),assoc (T.map ((l.app X)ᘁ)),
    assoc (l.app _),p.iso.inv_hom_id_app,comp_id]
  exact e

end CatLib.Bimonad.Sovereign
