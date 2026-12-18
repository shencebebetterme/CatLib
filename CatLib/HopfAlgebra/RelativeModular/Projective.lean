/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:52:11 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.NicholsZoellerField
public import Mathlib.Algebra.Module.Projective

/-! # Projectivity over a Hopf subalgebra by scalar extension and retraction -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExtension
open Coalgebra HopfAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

theorem free_restrict {R S M : Type*} [Ring R] [Ring S] [AddCommGroup M]
    [Module S M] [Module.Free S M] (i : R →+* S)
    (hi : letI := Module.compHom S i; Module.Free R S) :
    letI := Module.compHom M i
    Module.Free R M := by
  let := Module.compHom S i
  let := Module.compHom M i
  let : Module.Free R S := hi
  let e := (Module.Free.chooseBasis S M).repr
  let g : M ≃ₗ[R] (Module.Free.ChooseBasisIndex S M →₀ S) :=
    { e.toAddEquiv with
      map_smul' := fun r x => e.map_smul (i r) x }
  exact Module.Free.of_equiv g.symm

variable (k : Type*) [Field k] (K : Type*) [Field K] [Algebra k K]
    {B A : Type*} [Ring B] [Ring A] [HopfAlgebra k B] [HopfAlgebra k A]

theorem free_includeRight :
    letI := Module.compHom (K ⊗[k] B)
      (Algebra.TensorProduct.includeRight : B →ₐ[k] K ⊗[k] B).toRingHom
    Module.Free B (K ⊗[k] B) := by
  let := Module.compHom (K ⊗[k] B)
    (Algebra.TensorProduct.includeRight : B →ₐ[k] K ⊗[k] B).toRingHom
  let e : B ⊗[k] K ≃ₗ[B] K ⊗[k] B :=
    { (TensorProduct.comm k B K).toAddEquiv with
      map_smul' := by
        intro b x
        change TensorProduct.comm k B K (b • x) = (1 ⊗ₜ[k] b) * TensorProduct.comm k B K x
        induction x using TensorProduct.inductionOn with
        | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, mul_add]
        | tmul x y => rw [TensorProduct.smul_tmul', TensorProduct.comm_tmul,
            TensorProduct.comm_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]; rfl }
  exact Module.Free.of_equiv e

variable (f : B →ₐc[k] A)

theorem projective_of_baseChange
    (h :
      letI := Module.compHom (K ⊗[k] A)
        (Bialgebra.TensorProduct.map (BialgHom.id K K) f).toAlgHom.toRingHom
      Module.Free (K ⊗[k] B) (K ⊗[k] A)) :
    letI := Module.compHom A f.toAlgHom.toRingHom
    Module.Projective B A := by
  let g := Bialgebra.TensorProduct.map (BialgHom.id K K) f
  let i := (Algebra.TensorProduct.includeRight : B →ₐ[k] K ⊗[k] B).toRingHom
  let := Module.compHom A f.toAlgHom.toRingHom
  let := Module.compHom (K ⊗[k] A) g.toAlgHom.toRingHom
  let := Module.compHom (K ⊗[k] A) i
  let : Module.Free (K ⊗[k] B) (K ⊗[k] A) := h
  let : Module.Free B (K ⊗[k] A) := free_restrict i (free_includeRight k K)
  obtain ⟨p, hp⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1 : K) ≠ 0)
  have act (b : B) (t : K) (x : A) : b • (t ⊗ₜ[k] x) = t ⊗ₜ[k] (f b * x) := by
    change g (1 ⊗ₜ[k] b) * (t ⊗ₜ[k] x) = _
    change (1 ⊗ₜ[k] f b) * (t ⊗ₜ[k] x) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  let j : A →ₗ[B] K ⊗[k] A :=
    { toFun := fun x => 1 ⊗ₜ[k] x
      map_add' := fun _ _ => TensorProduct.tmul_add ..
      map_smul' := fun b x => (act b 1 x).symm }
  let q := (TensorProduct.lid k A).toLinearMap ∘ₗ TensorProduct.map p (LinearMap.id (M := A))
  let r : K ⊗[k] A →ₗ[B] A :=
    { q.toAddMonoidHom with
      map_smul' := by
        intro b z
        change q (b • z) = f b * q z
        induction z using TensorProduct.inductionOn with
        | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, mul_add]
        | tmul t x => rw [act]; simp [q] }
  apply Module.Projective.of_split j r
  apply LinearMap.ext
  intro x
  change q (1 ⊗ₜ[k] x) = x
  simp [q, hp]

theorem projective_left [FiniteDimensional k A] (hf : Function.Injective f) :
    letI := Module.compHom A f.toAlgHom.toRingHom
    Module.Projective B A := by
  apply projective_of_baseChange k (AlgebraicClosure k) f
  exact free_of_injective_bialgHom (AlgebraicClosure k) _
    (bialgHom_baseChange_injective k (AlgebraicClosure k) f hf)

end CatLib.HopfExtension
