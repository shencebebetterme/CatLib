/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 10:15:28 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.NoetherDeuring
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # Descent of a finite basis along an algebraic field extension -/

@[expose] public section
namespace CatLib.FiniteModuleRep
open scoped TensorProduct
open TensorProduct Module
set_option backward.isDefEq.respectTransparency false
variable {k K B H : Type*} [Field k] [Field K] [Algebra k K] [Algebra.IsIntegral k K]
    [Ring B] [Ring H] [Algebra k B] [Algebra k H]
    [FiniteDimensional k B] [FiniteDimensional k H]

theorem descend_basis (f : B →ₐ[k] H) (g : K ⊗[k] B →ₐ[K] K ⊗[k] H)
    (hg : ∀ b, g ((1:K) ⊗ₜ[k] b) = 1 ⊗ₜ[k] f b) {n : ℕ}
    (h : letI := Module.compHom (K ⊗[k] H) g.toRingHom
         Nonempty ((K ⊗[k] H) ≃ₗ[K ⊗[k] B] (Fin n → K ⊗[k] B))) :
    letI := Module.compHom H f.toRingHom
    Nonempty (H ≃ₗ[B] (Fin n → B)) := by
  let := Module.compHom H f.toRingHom
  let := Module.compHom (K ⊗[k] H) g.toRingHom
  let : IsScalarTower k B H := IsScalarTower.of_algebraMap_smul fun a x => by
    change f (algebraMap k B a) * x = a • x
    rw [f.commutes,Algebra.smul_def]
  let : IsScalarTower K (K ⊗[k] B) (K ⊗[k] H) :=
    IsScalarTower.of_algebraMap_smul fun a x => by
      change g (algebraMap K (K ⊗[k] B) a) * x = a • x
      rw [g.commutes,Algebra.smul_def]
  obtain ⟨e⟩ := h
  let p := piRight k K K (fun _ : Fin n => B)
  apply noether_deuring ((e.restrictScalars K).trans p.symm)
  intro b x
  have left : ((Algebra.lsmul k k H) b).lTensor K x = ((1:K) ⊗ₜ[k] b) • x := by
    change _ = g ((1:K) ⊗ₜ[k] b) * x
    rw [hg]
    induction x with
    | tmul a z =>
      rw [LinearMap.lTensor_tmul,Algebra.TensorProduct.tmul_mul_tmul,one_mul]
      rfl
    | add x y hx hy => rw [map_add,mul_add,hx,hy]
  have right (y : K ⊗[k] (Fin n → B)) :
      p (((Algebra.lsmul k k (Fin n → B)) b).lTensor K y) = ((1:K) ⊗ₜ[k] b) • p y := by
    induction y with
    | tmul a v =>
      ext i
      change a ⊗ₜ[k] (b * v i) = ((1:K) ⊗ₜ[k] b) * (a ⊗ₜ[k] v i)
      rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul]
    | add x y hx hy => rw [map_add,map_add,map_add,smul_add,hx,hy]
  apply p.injective
  simp only [LinearEquiv.trans_apply,LinearEquiv.restrictScalars_apply,
    right,LinearEquiv.apply_symm_apply,left,map_smul]

end CatLib.FiniteModuleRep
