/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:39:59 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Adjoint

/-! # Naturality and equivariance for a single regular-representation test
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
open Coalgebra WithConv HopfAlgebra YetterDrinfeld
open scoped RingTheory.LinearMap ModuleCat
local notation "C" => FiniteModuleRep k H
local notation "L" => regular k H
local notation "R₀" => rightMul k H

variable {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Let the regular factor act in a given representation. -/
def coefficientAction (p : V →ₗ[k] H ⊗[k] W) (S : C) :
    V ⊗[k] S.V →ₗ[k] S.V ⊗[k] W :=
  TensorProduct.lift (((LinearMap.rTensorHom W).comp S.ρ.toLinearMap.flip).flip.comp p)

omit [FiniteDimensional k H] in
theorem coefficientAction_apply (p : V →ₗ[k] H ⊗[k] W) (S : C) (v : V) (s : S.V) :
    coefficientAction k H p S (v ⊗ₜ[k] s) = (S.eval s).rTensor W (p v) := rfl

theorem coefficientAction_regular (p : V →ₗ[k] H ⊗[k] W) (v : V) :
    coefficientAction k H p (L) (v ⊗ₜ[k] (1 : H)) = p v := by
  have e : (L).eval (1 : H) = (LinearMap.id : H →ₗ[k] H) := LinearMap.ext fun a => mul_one a
  rw [coefficientAction_apply, e]
  simp
  rfl

omit [FiniteDimensional k H] in
theorem coefficientAction_natural (p : V →ₗ[k] H ⊗[k] W) {S S' : C} (f : S ⟶ S')
    (v : V) (s : S.V) :
    coefficientAction k H p S' (v ⊗ₜ[k] f.hom.hom s) =
      f.hom.hom.rTensor W (coefficientAction k H p S (v ⊗ₜ[k] s)) := by
  rw [coefficientAction_apply, coefficientAction_apply, ← eval_map, LinearMap.rTensor_comp_apply]

variable (X Y : FiniteModuleRep k H)

/-- The relation at the two free generators. -/
theorem coefficientAction_generator (p : X ⟶ adjoint k H Y) (x : X.V) (h : H) :
    coefficientAction k H (W := Y.V) p.hom.hom (L)
        ((tensor X (L)).ρ h (x ⊗ₜ[k] (1 : H))) =
      (tensor (L) Y).ρ h (p.hom.hom x) := by
  let r := ℛ k h
  rw [tensor_ρ_apply_tmul, ← r.eq, map_sum, map_sum, ← adjoint_comm k H Y X p x h r]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.map_tmul, eval_apply, eval_apply, regular_ρ_apply, mul_one,
    coefficientAction_apply]
  rfl

theorem coefficientAction_comm (p : X ⟶ adjoint k H Y) (S : C) (h : H)
    (t : X.V ⊗[k] S.V) :
    coefficientAction k H (W := Y.V) p.hom.hom S ((tensor X S).ρ h t) =
      (tensor S Y).ρ h (coefficientAction k H (W := Y.V) p.hom.hom S t) := by
  induction t with
  | add t u ht hu => simp only [map_add, ht, hu]
  | tmul x s =>
    let f := (QuantumDouble.regularHomEquiv k H S).symm s
    let g := tensorMap (𝟙 X) f
    let b := tensorMap f (𝟙 Y)
    let l := coefficientAction k H (W := Y.V) p.hom.hom
    have e : l S ∘ₗ g.hom.hom = b.hom.hom ∘ₗ l (L) :=
      TensorProduct.ext' fun v z => coefficientAction_natural k H (W := Y.V) p.hom.hom f v z
    have d : g.hom.hom (x ⊗ₜ[k] (1 : H)) = x ⊗ₜ[k] s := by
      change x ⊗ₜ[k] S.ρ 1 s = _
      rw [map_one, Module.End.one_apply]
    change l S _ = (tensor S Y).ρ h (l S _)
    rw [← d, ← g.comm]
    have a (z : (tensor X (L)).V) : l S (g.hom.hom z) = b.hom.hom (l (L) z) :=
      LinearMap.congr_fun e z
    rw [a, a, ← b.comm]
    exact congrArg b.hom.hom ((coefficientAction_generator k H X Y p x h).trans
      (congrArg ((tensor (L) Y).ρ h) (coefficientAction_regular k H (W := Y.V)
        p.hom.hom x).symm))

end CatLib.FiniteModuleRep
