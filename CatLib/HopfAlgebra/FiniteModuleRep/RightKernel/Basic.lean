/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 00:15:29 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.Basic
public import CatLib.HopfAlgebra.FiniteModuleRep.Dual

/-! # Right coideal subalgebras and right kernels -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Coalgebra MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k H : Type*} [Field k] [Ring H] [Bialgebra k H]

/-- The coproduct of A factors through A ⊗ H. -/
def IsRightCoidealSubalgebra (A : Subalgebra k H) : Prop :=
  ∀ a ∈ A, ∃ z : A ⊗[k] H, TensorProduct.map A.val.toLinearMap LinearMap.id z = comul a

namespace FiniteModuleRep
variable (M : FiniteModuleRep k H)

/-- The first tensor factor carries the tested representation. -/
def rightKernel : Subalgebra k H where
  carrier := {a | ∀ (X : FiniteModuleRep k H) (x : X.V) (m : M.V),
    (tensor M X).ρ a (m ⊗ₜ[k] x) = m ⊗ₜ[k] (X.ρ a x)}
  algebraMap_mem' r := by
    intro X x m
    rw [AlgHom.commutes,AlgHom.commutes]
    change r • (m ⊗ₜ[k] x) = m ⊗ₜ[k] (r • x)
    rw [TensorProduct.tmul_smul]
  add_mem' {a b} ha hb := by
    intro X x m
    simp only [map_add,LinearMap.add_apply,ha X x m,hb X x m,TensorProduct.tmul_add]
  mul_mem' {a b} ha hb := by
    intro X x m
    rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,hb X x m,ha]
  zero_mem' := by
    intro X x m
    rw [map_zero,map_zero,LinearMap.zero_apply,LinearMap.zero_apply,TensorProduct.tmul_zero]
  one_mem' := by
    intro X x m
    rw [map_one,map_one,Module.End.one_apply,Module.End.one_apply]

namespace rightKernel
variable {M} {a : H}

theorem acts (h : a ∈ rightKernel M) (m : M.V) :
    M.ρ a m = counit (R := k) a • m := by
  have e := rightUnitor_comm M a (m ⊗ₜ[k] (1 : k))
  rw [h,TensorProduct.rid_tmul,TensorProduct.rid_tmul,one_smul,unit_ρ_apply,mul_one] at e
  exact e.symm

theorem mem_iff [FiniteDimensional k H] :
    a ∈ rightKernel M ↔ ∀ m : M.V,
      TensorProduct.map (M.eval m) LinearMap.id (comul (R := k) a) = m ⊗ₜ[k] a := by
  constructor
  · intro h m
    obtain ⟨X,x,hx⟩ := exists_bijective_eval k H
    let e := LinearEquiv.ofBijective (X.eval x) hx
    apply (TensorProduct.congr (LinearEquiv.refl k M.V) e).injective
    change TensorProduct.map LinearMap.id (X.eval x) _ = TensorProduct.map LinearMap.id (X.eval x) _
    rw [TensorProduct.map_map,LinearMap.comp_id,LinearMap.id_comp,TensorProduct.map_tmul]
    exact (tensor_ρ_apply_tmul M X a m x).symm.trans (h X x m)
  intro h X x m
  have w := congrArg (TensorProduct.map (LinearMap.id (R := k) (M := M.V)) (X.eval x)) (h m)
  rw [TensorProduct.map_map,LinearMap.comp_id,LinearMap.id_comp,TensorProduct.map_tmul] at w
  exact (tensor_ρ_apply_tmul M X a m x).trans w

theorem le_iff {A : Subalgebra k H} (ha : IsRightCoidealSubalgebra A) :
    A ≤ rightKernel M ↔ ∀ a ∈ A, ∀ m, M.ρ a m = counit (R := k) a • m := by
  refine ⟨fun h _ u => acts (h u),?_⟩
  intro h a u X x m
  obtain ⟨z,hz⟩ := ha a u
  rw [tensor_ρ_apply_tmul,← hz]
  have e : TensorProduct.map (M.eval m) (X.eval x)
      (TensorProduct.map A.val.toLinearMap LinearMap.id z) =
      m ⊗ₜ[k] X.eval x (TensorProduct.lid k H
        (TensorProduct.map (counit (R := k)) LinearMap.id
          (TensorProduct.map A.val.toLinearMap LinearMap.id z))) := by
    clear hz
    induction z with
    | add y t iy it => simp only [map_add,TensorProduct.tmul_add,iy,it]
    | tmul b c =>
      simp only [TensorProduct.map_tmul,LinearMap.id_apply,TensorProduct.lid_tmul,map_smul,
        eval_apply]
      erw [h _ b.property,TensorProduct.smul_tmul]
      rfl
  have eq : TensorProduct.map (counit (R := k)) LinearMap.id (comul a) = (1 : k) ⊗ₜ[k] a :=
    rTensor_counit_comul a
  rw [hz,eq,TensorProduct.lid_tmul,one_smul] at e
  rw [hz]
  exact e

end rightKernel
end FiniteModuleRep
end CatLib
