/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:59:14 +08:00
-/
module

public import CatLib.TensorCategory.Module.LineatorTransport
public import CatLib.TensorCategory.Module.ExteriorComposition

/-! # Transport of module structures on a family of exterior functors -/

@[expose] public section
noncomputable section
namespace CatLib.MixedRankOne.ExteriorAction
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {k : Type l} [Field k] {A C M N : Type*}
    [Category.{v} A] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [Abelian C] [Linear k C]
    [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    [MonoidalLeftAction A M] [MonoidalLeftAction A N]
    {T : DeligneTensorProduct.{v,max (v+1) l} k C M N}
    (P : C ⥤ ModuleFunctor A M N)
    (e : P ⋙ ModuleFunctor.forget ≅ Functor.curry.obj T.tensor.obj)

local notation "D" => Functor.curry.obj T.tensor.obj

def transported (x : C) : ModuleFunctor A M N where
  toFunctor := (D).obj x
  linear := ModuleFunctor.transportLinear A (F := (P.obj x).toFunctor) (e.app x)

def familyIso (x : C) : P.obj x ≅ transported P e x := by
  let i : (P.obj x).toFunctor ≅ (transported P e x).toFunctor := e.app x
  have t : IsModuleNatTrans A i.hom := by
    intro X m
    change μₗ (P.obj x).toFunctor X m ≫ i.hom.app (X ⊙ₗ m) =
      X ⊴ₗ i.hom.app m ≫ X ⊴ₗ i.inv.app m ≫ μₗ (P.obj x).toFunctor X m ≫ i.hom.app (X ⊙ₗ m)
    rw [← actionHomRight_comp_assoc,i.hom_inv_id_app,actionHomRight_id,Category.id_comp]
  exact ModuleFunctor.isoMk i t (IsModuleNatTrans.inv (C := A) i t)

/-- A natural family of module functors presenting the exterior product
determines a compatible lineator on every slice. -/
def ofIso : ExteriorAction A T where
  linear x := (transported P e x).linear
  comm {x y} f := by
    let a := (familyIso P e x).inv ≫ P.map f ≫ (familyIso P e y).hom
    have q : (D).map f = a.hom := by
      change _ = e.inv.app x ≫ (P ⋙ ModuleFunctor.forget).map f ≫ e.hom.app y
      rw [e.hom.naturality,← Category.assoc,e.inv_hom_id_app,Category.id_comp]
    rw [q]
    exact a.comm

end CatLib.MixedRankOne.ExteriorAction
