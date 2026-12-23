/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:44:28 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.TwistEvaluation
public import CatLib.HopfAlgebra.FiniteModuleRep.Monoidal

/-! # Left kernels of representations of a bialgebra -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Coalgebra MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k H : Type*} [Field k] [Ring H] [Bialgebra k H]
    (M N : FiniteModuleRep k H)

/-- Test the second tensor leg against M. Testing the first against the
regular module suffices for a finite-dimensional bialgebra. -/
def leftKernel : Subalgebra k H where
  carrier := {a | ∀ (X : FiniteModuleRep k H) (x : X.V) (m : M.V),
    (tensor X M).ρ a (x ⊗ₜ[k] m) = (X.ρ a x) ⊗ₜ[k] m}
  algebraMap_mem' r := by
    intro X x m
    rw [AlgHom.commutes,AlgHom.commutes]
    change r • (x ⊗ₜ[k] m) = (r • x) ⊗ₜ[k] m
    rw [TensorProduct.smul_tmul']
  add_mem' {a b} ha hb := by
    intro X x m
    simp only [map_add,LinearMap.add_apply,ha X x m,hb X x m,TensorProduct.add_tmul]
  mul_mem' {a b} ha hb := by
    intro X x m
    rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,hb X x m,ha]
  zero_mem' := by
    intro X x m
    rw [map_zero,map_zero,LinearMap.zero_apply,LinearMap.zero_apply,TensorProduct.zero_tmul]
  one_mem' := by
    intro X x m
    rw [map_one,map_one,Module.End.one_apply,Module.End.one_apply]

namespace leftKernel
variable {M N} {a : H}

theorem acts (h : a ∈ leftKernel M) (m : M.V) :
    M.ρ a m = counit (R := k) a • m := by
  have e := leftUnitor_comm M a ((1 : k) ⊗ₜ[k] m)
  rw [h,TensorProduct.lid_tmul,TensorProduct.lid_tmul,one_smul,unit_ρ_apply,mul_one] at e
  exact e.symm

/-- The Sweedler formula (5.1). -/
theorem mem_iff [FiniteDimensional k H] :
    a ∈ leftKernel M ↔ ∀ m : M.V,
      TensorProduct.map LinearMap.id (M.eval m) (comul (R := k) a) = a ⊗ₜ[k] m := by
  constructor
  · intro h m
    obtain ⟨X,x,hx⟩ := exists_bijective_eval k H
    let e := LinearEquiv.ofBijective (X.eval x) hx
    apply (TensorProduct.congr e (LinearEquiv.refl k M.V)).injective
    change TensorProduct.map (X.eval x) LinearMap.id _ = TensorProduct.map (X.eval x) LinearMap.id _
    rw [TensorProduct.map_map,LinearMap.comp_id,LinearMap.id_comp,TensorProduct.map_tmul]
    exact (tensor_ρ_apply_tmul X M a x m).symm.trans (h X x m)
  intro h X x m
  have w := congrArg (TensorProduct.map (X.eval x) (LinearMap.id (R := k) (M := M.V))) (h m)
  rw [TensorProduct.map_map,LinearMap.comp_id,LinearMap.id_comp,TensorProduct.map_tmul] at w
  exact (tensor_ρ_apply_tmul X M a x m).trans w

theorem unit (a : H) : a ∈ leftKernel (𝟙_ (FiniteModuleRep k H)) := by
  intro X x r
  apply (TensorProduct.rid k X.V).injective
  erw [rightUnitor_comm X a (x ⊗ₜ[k] (r : k)),TensorProduct.rid_tmul,TensorProduct.rid_tmul,map_smul]

theorem mul_tensor (h : a ∈ leftKernel M) (j : a ∈ leftKernel N) :
    a ∈ leftKernel (M ⊗ N) := by
  intro X x t
  induction t using TensorProduct.inductionOn with
  | add m n hm hn => simp only [TensorProduct.tmul_add,map_add,hm,hn]
  | tmul m n =>
    have e := associator_comm X M N a ((x ⊗ₜ[k] m) ⊗ₜ[k] n)
    rw [j,h,TensorProduct.assoc_tmul,TensorProduct.assoc_tmul] at e
    exact e.symm

theorem of_retract (f : N ⟶ M) (g : M ⟶ N) (e : f ≫ g = 𝟙 N)
    (h : a ∈ leftKernel M) : a ∈ leftKernel N := by
  intro X x n
  have t := (X ◁ g).comm a (x ⊗ₜ[k] f.hom.hom n)
  change TensorProduct.map LinearMap.id g.hom.hom
    ((tensor X M).ρ a (x ⊗ₜ[k] f.hom.hom n)) =
    (tensor X N).ρ a (TensorProduct.map LinearMap.id g.hom.hom (x ⊗ₜ[k] f.hom.hom n)) at t
  have z : g.hom.hom (f.hom.hom n) = n := congrArg (fun u : N ⟶ N => u.hom.hom n) e
  rw [h,TensorProduct.map_tmul,TensorProduct.map_tmul,z,LinearMap.id_apply,LinearMap.id_apply] at t
  exact t.symm

end leftKernel
end CatLib.FiniteModuleRep
