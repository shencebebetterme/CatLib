/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:18:15 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.DualAction
public import Mathlib.CategoryTheory.Monoidal.Opposite

/-! # Transposition of finite modules over commutative algebras -/
@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory MonoidalCategory Opposite
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
universe u v
variable {k : Type u} [Field k] {A : Type v} [Ring A] [IsMulCommutative A]
variable [Algebra k A]

def covectors (X : FiniteModuleRep k A) : FiniteModuleRep k A :=
  dualOf X LinearMap.id rfl (fun a b => (inferInstance : IsMulCommutative A).is_comm.comm a b)

def transpose {X Y : FiniteModuleRep k A} (f : X ⟶ Y) : covectors Y ⟶ covectors X :=
  ⟨ModuleCat.ofHom f.hom.hom.dualMap,fun a p => by
    change Module.Dual k Y.V at p
    exact LinearMap.ext fun x => congrArg p (f.comm a x).symm⟩

def covectorFunctor (k : Type u) (A : Type v) [Field k] [Ring A] [IsMulCommutative A]
    [Algebra k A] : (FiniteModuleRep k A)ᵒᵖ ⥤ FiniteModuleRep k A where
  obj V := covectors V.unop
  map f := transpose f.unop
  map_id _ := rfl
  map_comp _ _ := rfl

def double (X : FiniteModuleRep k A) : X ≅ covectors (covectors X) :=
  isoMk (Module.evalEquiv k X.V).toModuleIso (fun _ _ => rfl)

def transposition (k : Type u) (A : Type v) [Field k] [Ring A] [IsMulCommutative A]
    [Algebra k A] : (FiniteModuleRep k A)ᵒᵖ ≌ FiniteModuleRep k A where
  functor := covectorFunctor k A
  inverse := opOp _ ⋙ (covectorFunctor k A).op
  unitIso := (NatIso.ofComponents (fun X => (double X.unop).op) (fun _ => rfl)).symm
  counitIso := (NatIso.ofComponents double (fun _ => rfl)).symm
  functor_unitIso_comp X := by
    change (covectorFunctor k A).map (double X.unop).inv.op ≫ (double (covectors X.unop)).inv = _
    rw [← cancel_epi ((covectorFunctor k A).map (double X.unop).hom.op),
      ← Category.assoc,← Functor.map_comp,← op_comp,Iso.inv_hom_id,op_id,CategoryTheory.Functor.map_id,
      Category.id_comp,Category.comp_id]
    rw [← cancel_epi (double (covectors X.unop)).hom,Iso.hom_inv_id]
    rfl

end CatLib.FiniteModuleRep