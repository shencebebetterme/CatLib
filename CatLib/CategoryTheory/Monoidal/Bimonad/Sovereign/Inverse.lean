/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:55:21 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Sovereign.Pivots

/-! # The inverse square using the right antipode -/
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

open Integral

def comparison (X : C) : X ≅ (doubleDual C).obj (ᘁ(ᘁX)) :=
  lr X ≪≫ dualIso (lr (ᘁX)).symm

theorem comparison_nat {X Y : C} (f : X ⟶ Y) :
    f ≫ (comparison Y).hom =
      (comparison X).hom ≫ (doubleDual C).map (ᘁ(ᘁf)) := by
  change f ≫ (lr Y).hom ≫ ((lr (ᘁY)).inv)ᘁ =
    ((lr X).hom ≫ ((lr (ᘁX)).inv)ᘁ) ≫ ((ᘁ(ᘁf))ᘁ)ᘁ
  rw [← assoc,lr_nat,assoc,assoc,← comp_rightAdjointMate,← comp_rightAdjointMate]
  have h := lr_nat (ᘁf)
  rw [← Iso.inv_comp_eq,← assoc,← Iso.eq_comp_inv] at h
  rw [h]

def reversePivot (X : C) : X ≅ ᘁ(ᘁX) :=
  comparison X ≪≫ (p.iso.app _).symm

theorem reverse_nat {X Y : C} (f : X ⟶ Y) :
    f ≫ (reversePivot p Y).hom = (reversePivot p X).hom ≫ ᘁ(ᘁf) := by
  rw [reversePivot,reversePivot,Iso.trans_hom,Iso.trans_hom,← assoc,comparison_nat,assoc,assoc]
  exact congrArg (_ ≫ ·) (p.iso.inv.naturality (ᘁ(ᘁf)))

def squareIso (X : C) : T.obj X ≅ T.obj X where
  hom := (square l r p).app X
  inv := (inv (square l r p)).app X
  hom_inv_id := congrArg (fun z : T ⟶ T => z.app X) (IsIso.hom_inv_id (square l r p))
  inv_hom_id := congrArg (fun z : T ⟶ T => z.app X) (IsIso.inv_hom_id (square l r p))

theorem inverse_action (M : T.Algebra) :
    letI := preferred l r
    (inv (square l r p)).app M.A ≫ M.a ≫ (reversePivot p M.A).hom =
      T.map (reversePivot p M.A).hom ≫ (ᘁ(ᘁM)).a := by
  let := preferred l r
  let N := ᘁ(ᘁM)
  let q := (reversePivot p M.A).hom
  have e : q ≫ p.iso.hom.app N.A = (comparison M).hom.f := by
    change ((comparison M.A).hom ≫ p.iso.inv.app (ᘁ(ᘁM.A))) ≫ p.iso.hom.app (ᘁ(ᘁM.A)) =
      (comparison M.A).hom
    rw [assoc,p.iso.inv_hom_id_app,comp_id]
  have t : (square l r p).app M.A ≫ T.map q = T.map q ≫ (square l r p).app N.A :=
    ((square l r p).naturality q).symm
  apply (cancel_epi (squareIso l r p M.A).hom).mp
  apply (cancel_mono (p.iso.hom.app N.A)).mp
  change ((square l r p).app M.A ≫ _ ≫ _ ≫ q) ≫ _ = (_ ≫ T.map q ≫ N.a) ≫ _
  have w : (square l r p).app M.A ≫ (inv (square l r p)).app M.A = 𝟙 _ :=
    (squareIso l r p M.A).hom_inv_id
  erw [← assoc ((square l r p).app _),w,id_comp,assoc,e,← assoc _ (T.map q),t,
    assoc (T.map q),assoc (T.map q),assoc ((square l r p).app N.A),action l r p N,← T.map_comp_assoc,e]
  exact (comparison M).hom.h.symm

/-- The second formula of Proposition 7.3, with the canonical comparisons retained. -/
theorem inverse_formula (X : C) :
    (inv (square l r p)).app X = T.map (reversePivot p X).hom ≫ T.map (ᘁ(r.app X)) ≫
      r.app (ᘁ(T.obj X)) ≫ (reversePivot p (T.obj X)).inv := by
  let := preferred l r
  apply (cancel_mono (reversePivot p (T.obj X)).hom).mp
  have e := congrArg (fun f => T.map (T.η.app X) ≫ f) (inverse_action l r p (T.free.obj X))
  change T.map (T.η.app X) ≫ (inv (square l r p)).app (T.obj X) ≫ T.μ.app X ≫
      (reversePivot p (T.obj X)).hom =
    T.map (T.η.app X) ≫ T.map (reversePivot p (T.obj X)).hom ≫
      T.map (ᘁ(r.action (T.free.obj X))) ≫ r.app (ᘁ(T.obj X)) at e
  erw [← assoc,(inv (square l r p)).naturality (T.η.app X),assoc,T.right_unit_assoc,
    ← T.map_comp_assoc (T.η.app X),reverse_nat p (T.η.app X),T.map_comp,assoc (T.map (reversePivot p X).hom),
    ← T.map_comp_assoc _ (ᘁ(r.action (T.free.obj X))),← comp_leftAdjointMate,r.recover] at e
  rw [assoc,assoc,assoc,Iso.inv_hom_id,comp_id]
  exact e

end CatLib.Bimonad.Sovereign
