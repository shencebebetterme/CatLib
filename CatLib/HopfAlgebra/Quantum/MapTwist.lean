/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 07:46:21 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.TwistedBialgebra

/-! # Transporting a normalized twist along a bialgebra map -/

@[expose] public section
noncomputable section
namespace CatLib.IsBialgebraTwist
open TensorProduct Coalgebra
set_option backward.isDefEq.respectTransparency false

variable {k H B : Type*} [Field k] [Ring H] [Ring B] [Bialgebra k H] [Bialgebra k B]
    (f : H →ₐc[k] B)
local notation "F" => Algebra.TensorProduct.map f.toAlgHom f.toAlgHom
local notation "G" => Algebra.TensorProduct.map f.toAlgHom (F)

def push (J : (H ⊗[k] H)ˣ) := Units.map (F).toMonoidHom J

theorem left (x : H ⊗[k] H) :
    TensorProduct.lid k B ((counit (R := k)).rTensor B ((F) x)) =
      f (TensorProduct.lid k H ((counit (R := k)).rTensor H x)) := by
  induction x with
  | tmul a b =>
    change counit (R := k) (f a) • f b = f (counit (R := k) a • b)
    rw [CoalgHomClass.counit_comp_apply,map_smul]
  | add x y hx hy => simp only [map_add,hx,hy]

theorem right (x : H ⊗[k] H) :
    TensorProduct.rid k B ((counit (R := k)).lTensor B ((F) x)) =
      f (TensorProduct.rid k H ((counit (R := k)).lTensor H x)) := by
  induction x with
  | tmul a b =>
    change counit (R := k) (f b) • f a = f (counit (R := k) b • a)
    rw [CoalgHomClass.counit_comp_apply,map_smul]
  | add x y hx hy => simp only [map_add,hx,hy]

theorem delta_right (x : H ⊗[k] H) :
    (G) ((comul (R := k)).lTensor H x) = (comul (R := k)).lTensor B ((F) x) := by
  induction x with
  | tmul a b =>
    change f a ⊗ₜ[k] TensorProduct.map f.toLinearMap f.toLinearMap (comul b) =
      f a ⊗ₜ[k] comul (f b)
    rw [← CoalgHomClass.map_comp_comul_apply f]
    rfl
  | add x y hx hy => simp only [map_add,hx,hy]

theorem delta_left (x : H ⊗[k] H) :
    Algebra.TensorProduct.map (F) f.toAlgHom ((comul (R := k)).rTensor H x) =
      (comul (R := k)).rTensor B ((F) x) := by
  induction x with
  | tmul a b =>
    change TensorProduct.map f.toLinearMap f.toLinearMap (comul a) ⊗ₜ[k] f b =
      comul (f a) ⊗ₜ[k] f b
    rw [← CoalgHomClass.map_comp_comul_apply f]
    rfl
  | add x y hx hy => simp only [map_add,hx,hy]

theorem reassoc (x : (H ⊗[k] H) ⊗[k] H) :
    (G) (TensorProduct.assoc k H H H x) = TensorProduct.assoc k B B B (Algebra.TensorProduct.map (F) f.toAlgHom x) := by
  induction x with
  | tmul a b =>
    induction a with
    | tmul a c => rfl
    | add p q hp hq => simp only [add_tmul,map_add,hp,hq]
  | add x y hx hy => simp only [map_add,hx,hy]

theorem map {J : (H ⊗[k] H)ˣ} (hJ : IsBialgebraTwist k J) :
    IsBialgebraTwist k (push f J) where
  counit_left := (left f J.val).trans (by rw [hJ.counit_left,map_one])
  counit_right := (right f J.val).trans (by rw [hJ.counit_right,map_one])
  cocycle := by
    have e := congrArg (G) hJ.cocycle
    rw [map_mul,delta_right,reassoc,map_mul,delta_left,Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul,map_one] at e
    exact e

end CatLib.IsBialgebraTwist
