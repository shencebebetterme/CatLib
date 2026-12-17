/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:53:02 +08:00
-/
module

public import CatLib.RepresentationTheory.ChevalleyLie
public import CatLib.LieTheory.DescendLieModule
public import CatLib.LieTheory.GaloisLieModule
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Chevalley's tensor product theorem for Lie modules (EGNO 4.12.1)

Over an algebraically closed field, the tensor products of simple submodules
generate the entire tensor product and are completely reducible. For any
field of characteristic zero, extend scalars to its algebraic closure, use
Galois stability of complete reducibility, then descend a projection.
-/

@[expose] public section
namespace CatLib.RepresentationTheory
open LieModule LieTheory LieAlgebra.ExtendScalars TensorProduct.AlgebraTensorModule
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable (k L V W : Type*) [Field k] [LieRing L] [LieAlgebra k L]
    [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]
    [AddCommGroup W] [Module k W] [LieRingModule L W] [LieModule k L W]

section BaseChange
variable (K : Type*) [Field K] [Algebra k K]

/-- The identification of the tensor product after scalar extension with
the extension of the tensor product intertwines the Lie actions. -/
theorem distribBaseChange_symm_lie (x : K ⊗[k] L)
    (z : (K ⊗[k] V) ⊗[K] (K ⊗[k] W)) :
    (distribBaseChange k K V W).symm ⁅x,z⁆ =
      ⁅x,(distribBaseChange k K V W).symm z⁆ := by
  let e := (distribBaseChange k K V W).symm
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [add_lie x y z, map_add, hx, hy, add_lie x y (e z)]
  | tmul a x =>
    have add {u t : (K ⊗[k] V) ⊗[K] (K ⊗[k] W)}
        (hu : e ⁅a ⊗ₜ[k] x,u⁆ = ⁅a ⊗ₜ[k] x,e u⁆)
        (ht : e ⁅a ⊗ₜ[k] x,t⁆ = ⁅a ⊗ₜ[k] x,e t⁆) :
        e ⁅a ⊗ₜ[k] x,u+t⁆ = ⁅a ⊗ₜ[k] x,e (u+t)⁆ := by
      rw [lie_add (a ⊗ₜ[k] x) u t,map_add,map_add,lie_add (a ⊗ₜ[k] x) (e u) (e t),hu,ht]
    induction z using TensorProduct.inductionOn with
    | add y z hy hz => exact add hy hz
    | tmul v w =>
      induction v using TensorProduct.inductionOn with
      | add v v' hv hv' =>
        rw [TensorProduct.add_tmul]
        exact add hv hv'
      | tmul b v =>
        induction w using TensorProduct.inductionOn with
        | add w w' hw hw' =>
          rw [TensorProduct.tmul_add]
          exact add hw hw'
        | tmul c w =>
          rw [TensorProduct.LieModule.lie_tmul_right,bracket_tmul,bracket_tmul,map_add,
            distribBaseChange_symm_tmul,distribBaseChange_symm_tmul,distribBaseChange_symm_tmul,
            bracket_tmul,TensorProduct.LieModule.lie_tmul_right,TensorProduct.tmul_add,
            mul_assoc,mul_left_comm b a c]

/-- Complete reducibility on the tensor product over an extension field
suffices to deduce it on the original tensor product. -/
theorem tensor_completelyReducible_of_extension
    [ComplementedLattice (LieSubmodule K (K ⊗[k] L) ((K ⊗[k] V) ⊗[K] (K ⊗[k] W)))] :
    ComplementedLattice (LieSubmodule k L (V ⊗[k] W)) := by
  let e := (distribBaseChange k K V W).symm
  let f : (K ⊗[k] V) ⊗[K] (K ⊗[k] W) →ₗ⁅K,K ⊗[k] L⁆ K ⊗[k] (V ⊗[k] W) :=
    { toLinearMap := e.toLinearMap
      map_lie' := fun {x z} => distribBaseChange_symm_lie k L V W K x z }
  have : ComplementedLattice (LieSubmodule K (K ⊗[k] L) (K ⊗[k] (V ⊗[k] W))) := by
    apply complementedLattice_of_sSup_atoms_eq_top
    apply top_unique
    intro z _
    obtain ⟨w,rfl⟩ := e.surjective z
    exact map_mem_lieSocle f w
  exact completelyReducible_of_baseChange k K L (V ⊗[k] W)

end BaseChange

variable [CharZero k] [FiniteDimensional k V] [FiniteDimensional k W]

section Semisimple
variable [ComplementedLattice (LieSubmodule k L V)] [ComplementedLattice (LieSubmodule k L W)]

/-- Over an algebraically closed field reduce to the simple submodules in both factors. -/
theorem chevalley_lie_of_isAlgClosed [IsAlgClosed k] :
    ComplementedLattice (LieSubmodule k L (V ⊗[k] W)) := by
  let S := lieSocle k L (V ⊗[k] W)
  have pure (x : V) (y : W) : x ⊗ₜ[k] y ∈ S := by
    let A := S.toSubmodule.comap ((TensorProduct.mk k V W).flip y)
    suffices A = ⊤ by exact show x ∈ A by rw [this]; exact Submodule.mem_top
    apply subspace_eq_top_of_contains_atoms (L := L)
    intro U hu v hv
    let B := S.toSubmodule.comap (TensorProduct.mk k V W v)
    suffices B = ⊤ by exact show y ∈ B by rw [this]; exact Submodule.mem_top
    apply subspace_eq_top_of_contains_atoms (L := L)
    intro R hr w hw
    have := irreducible_of_isAtom hu
    have := irreducible_of_isAtom hr
    have := chevalley_lie_of_triangularizable k L U R
    exact map_mem_lieSocle (TensorProduct.LieModule.mapIncl U R)
      ((⟨v,hv⟩ : U) ⊗ₜ[k] (⟨w,hw⟩ : R))
  apply complementedLattice_of_sSup_atoms_eq_top
  apply top_unique
  intro z hz
  clear hz
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => exact S.toSubmodule.add_mem hx hy
  | tmul x y => exact pure x y

/-- Chevalley's theorem over every characteristic-zero field for arbitrary
completely reducible finite-dimensional Lie modules. -/
theorem chevalley_lie_of_semisimple :
    ComplementedLattice (LieSubmodule k L (V ⊗[k] W)) := by
  let K := AlgebraicClosure k
  have := completelyReducible_baseChange k K L V
  have := completelyReducible_baseChange k K L W
  have := chevalley_lie_of_isAlgClosed K (K ⊗[k] L) (K ⊗[k] V) (K ⊗[k] W)
  exact tensor_completelyReducible_of_extension k L V W K

end Semisimple

/-- EGNO 4.12.1, Lie algebra case. No restriction on the dimension of the
Lie algebra or splitting assumptions on the irreducibles are needed. -/
theorem chevalley_lie [IsIrreducible k L V] [IsIrreducible k L W] :
    ComplementedLattice (LieSubmodule k L (V ⊗[k] W)) :=
  chevalley_lie_of_semisimple k L V W

end CatLib.RepresentationTheory
