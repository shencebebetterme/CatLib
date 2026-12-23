/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:49:35 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Left coideals and tensor-leg tests for the left kernel -/

@[expose] public section
noncomputable section
namespace CatLib
open Coalgebra Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace LeftCoideal

variable {k H V W : Type*} [Field k] [AddCommGroup H] [Module k H]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

def slice (f : Dual k H) : H ⊗[k] V →ₗ[k] V :=
  (TensorProduct.lid k V).toLinearMap ∘ₗ f.rTensor V

@[simp] theorem slice_tmul (f : Dual k H) (x : H) (v : V) :
    slice f (x ⊗ₜ[k] v) = f x • v := rfl

theorem slice_ext {s t : H ⊗[k] V} (h : ∀ f : Dual k H, slice f s = slice f t) : s = t := by
  let b := Module.Free.chooseBasis k H
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  ext i
  have coord (z : H ⊗[k] V) : TensorProduct.equivFinsuppOfBasisLeft b z i = slice (b.coord i) z := by
    induction z with
    | tmul x y => simp
    | add x y hx hy => simp [hx,hy]
  rw [coord,coord,h]

theorem slice_map (f : Dual k H) (p : V →ₗ[k] W) (z : H ⊗[k] V) :
    slice f (TensorProduct.map LinearMap.id p z) = p (slice f z) := by
  induction z with
  | tmul x y => simp
  | add x y hx hy => simp [hx,hy]

variable [Coalgebra k H]

def leg (f : Dual k H) : H →ₗ[k] H := slice f ∘ₗ comul

theorem leg_counit (f : Dual k H) (a : H) : counit (R := k) (leg f a) = f a := by
  have h : TensorProduct.map LinearMap.id (counit (R := k)) (comul a) = a ⊗ₜ[k] 1 :=
    lTensor_counit_comul a
  change counit _ = _
  unfold leg
  rw [LinearMap.comp_apply,← slice_map,h,slice_tmul,smul_eq_mul,mul_one]

theorem comul_leg (f : Dual k H) (a : H) :
    comul (R := k) (leg f a) = TensorProduct.map (leg f) LinearMap.id (comul a) := by
  have aux (t : (H ⊗[k] H) ⊗[k] H) :
      slice f (TensorProduct.assoc k H H H t) = TensorProduct.map (slice f) LinearMap.id t := by
    induction t with
    | add x y hx hy => simp [hx,hy]
    | tmul x y =>
      induction x with
      | add x z hx hz => simp only [TensorProduct.add_tmul,map_add,hx,hz]
      | tmul x z => simp [TensorProduct.smul_tmul']
  change comul (slice f (comul a)) = _
  rw [← slice_map]
  change slice f ((comul (R := k)).lTensor H (comul a)) = _
  rw [← coassoc_apply,aux]
  change TensorProduct.map _ _ (TensorProduct.map _ _ _) = _
  rw [TensorProduct.map_map,LinearMap.id_comp]
  rfl

end LeftCoideal

namespace FiniteModuleRep.leftKernel
open LeftCoideal
variable {k H : Type*} [Field k] [Ring H] [Bialgebra k H] [FiniteDimensional k H]
    {M : FiniteModuleRep k H} {a : H}

theorem coideal (h : a ∈ leftKernel M) (f : Dual k H) : leg f a ∈ leftKernel M := by
  apply mem_iff.mpr
  intro m
  rw [comul_leg,TensorProduct.map_map,LinearMap.id_comp,LinearMap.comp_id]
  have e := congrArg (TensorProduct.map (leg f) LinearMap.id) (mem_iff.mp h m)
  rwa [TensorProduct.map_map,LinearMap.comp_id,LinearMap.id_comp,TensorProduct.map_tmul,
    LinearMap.id_apply] at e

theorem leg_iff : a ∈ leftKernel M ↔ ∀ (f : Dual k H) (m : M.V),
    M.ρ (leg f a) m = f a • m := by
  constructor
  · intro h f m
    rw [acts (coideal h f),leg_counit]
  intro h
  apply mem_iff.mpr
  intro m
  apply slice_ext
  intro f
  rw [slice_map,slice_tmul]
  exact h f m

end FiniteModuleRep.leftKernel
end CatLib
