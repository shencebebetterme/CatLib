/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:15:29 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.UniversalRBasis
public import CatLib.HopfAlgebra.QuantumDouble.Gamma
public import CatLib.HopfAlgebra.QuantumDouble.Coproduct

/-! # The canonical element conjugates the coproduct to its opposite

On a pair of central representations, flip after R is the inverse of
Mathlib's half-braiding of the second object with the first. Naturality of
a fiber endomorphism with respect to this morphism is the third identity
in (8.8).
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble

open CategoryTheory MonoidalCategory FiniteModuleRep
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "B" => reconstructed k H
local notation "F" => fiber k H
local notation "C" => Center (FiniteModuleRep k H)
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid centerRigid repFiniteTensor centerFiniteTensor

/-- The canonical unit in the tensor square of the reconstructed double. -/
def universalR : ((B) ⊗[k] (B))ˣ := canonicalImage k H (ofAlgebra k H) (ofDual k H)

/-- Tensor product of the evaluation actions on a pair of central objects. -/
abbrev pairAction (X Y : C) := FiniteModuleRep.tensorAction ((comparison k H).obj X) ((comparison k H).obj Y)

/-- On any central pair the ordinary tensor swap after R is EGNO's crossing. -/
theorem universalR_apply (X Y : Center (FiniteModuleRep k H)) (t : X.1.V ⊗[k] Y.1.V) :
    TensorProduct.comm k X.1.V Y.1.V (pairAction k H X Y (universalR k H).val t) =
      (Y.2.β X.1).inv.hom.hom t := by
  have eq (v : H ⊗[k] WithConv (Module.Dual k H)) :
      pairAction k H X Y (Algebra.TensorProduct.map (ofAlgebra k H) (ofDual k H) v) =
        canonicalAction k H Y X.1 v := by
    induction v with
    | tmul a b => rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  change TensorProduct.comm k X.1.V Y.1.V
    (pairAction k H X Y (Algebra.TensorProduct.map (ofAlgebra k H) (ofDual k H) (canonical k H).val) t) = _
  rw [eq]
  induction t with
  | tmul x y => exact (gamma_apply k H Y X.1 x y).symm
  | add a b ha hb => simp only [map_add, ha, hb]

private theorem comul_rep (X Y : Center (FiniteModuleRep k H)) (a : B) (t : X.1.V ⊗[k] Y.1.V) :
    pairAction k H X Y (Coalgebra.comul (R := k) a) t = (a.asHom.app (X ⊗ Y)).hom t := by
  let := (isFiberFunctor k H).finite
  induction t with
  | tmul x y =>
    rw [tensorAction_apply_tmul]
    exact FiberEnd.comul_apply k (F) a x y
  | add a b ha hb => simp only [map_add, ha, hb]

private theorem flip_rep (X Y : Center (FiniteModuleRep k H)) (v : (B) ⊗[k] (B)) (t : X.1.V ⊗[k] Y.1.V) :
    TensorProduct.comm k X.1.V Y.1.V
      (pairAction k H X Y (Algebra.TensorProduct.comm k (B) (B) v) t) =
      pairAction k H Y X v (TensorProduct.comm k X.1.V Y.1.V t) := by
  induction v with
  | tmul a b =>
    induction t with
    | tmul x y => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

/-- The conjugation identity, in its equivalent intertwiner form. -/
theorem universalR_commutes_comul (a : B) :
    (universalR k H).val * Coalgebra.comul a =
      Algebra.TensorProduct.comm k (B) (B) (Coalgebra.comul a) * (universalR k H).val := by
  let := (isFiberFunctor k H).finite
  refine FiberEnd.tensor₂_ext k (F) fun Z W z w => ?_
  let t := z ⊗ₜ[k] w
  change TensorProduct.map (((comparison k H).obj Z).eval z) (((comparison k H).obj W).eval w) _ =
    TensorProduct.map (((comparison k H).obj Z).eval z) (((comparison k H).obj W).eval w) _
  rw [← tensorAction_apply_tmul, ← tensorAction_apply_tmul]
  apply (TensorProduct.comm k Z.1.V W.1.V).injective
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, universalR_apply,
    comul_rep, flip_rep, universalR_apply, comul_rep]
  let γ := (β_ W Z).inv
  have eh : (Center.forget _).mapIso (β_ W Z) = W.2.β Z.1 := Iso.ext rfl
  have ev := congrArg Iso.inv eh
  have nh := congrArg (fun f => (f : (F).obj (Z ⊗ W) ⟶ (F).obj (W ⊗ Z)).hom t)
    (a.asHom.naturality γ).symm
  change γ.f.hom.hom ((a.asHom.app (Z ⊗ W)).hom t) = (a.asHom.app (W ⊗ Z)).hom (γ.f.hom.hom t) at nh
  change γ.f = (W.2.β Z.1).inv at ev
  rwa [ev] at nh

end CatLib.QuantumDouble
