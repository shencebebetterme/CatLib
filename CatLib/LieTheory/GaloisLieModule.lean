/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:48:38 +08:00
-/
module

public import CatLib.LieTheory.GaloisSubspace
public import CatLib.LieTheory.LieSocle
public import Mathlib.Algebra.Lie.BaseChange

/-! # Complete reducibility after Galois extension

The sum of all simple submodules is stable under Galois conjugation. If the
original module was simple, a nonzero rational vector in this sum generates
the whole module. The general case follows by taking the images of the simple
submodules of the original representation.
-/

@[expose] public section
noncomputable section
namespace CatLib.LieTheory
set_option backward.isDefEq.respectTransparency false
open LieModule LieAlgebra.ExtendScalars GaloisSubspace
open scoped TensorProduct
variable {k K L V : Type*} [Field k] [Field K] [Algebra k K]
    [LieRing L] [LieAlgebra k L] [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]

theorem conjugate_lie (σ : K ≃ₐ[k] K) (x : K ⊗[k] L) (v : K ⊗[k] V) :
    conjugate σ ⁅x,v⁆ = ⁅conjugate σ x,conjugate σ v⁆ := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [add_lie x y v, map_add, map_add, add_lie (conjugate σ x) (conjugate σ y) (conjugate σ v),hx,hy]
  | tmul a x =>
    induction v using TensorProduct.inductionOn with
    | add v w hv hw => rw [lie_add,map_add,map_add,lie_add,hv,hw]
    | tmul b v => simp

/-- Pull back a submodule of a scalar extension by a field automorphism. -/
def conjugateSubmodule (σ : K ≃ₐ[k] K)
    (U : LieSubmodule K (K ⊗[k] L) (K ⊗[k] V)) : LieSubmodule K (K ⊗[k] L) (K ⊗[k] V) where
  carrier := {x | conjugate σ x ∈ U}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change conjugate σ (x+y) ∈ U
    rw [map_add]
    exact U.toSubmodule.add_mem hx hy
  smul_mem' := by
    intro a x hx
    change conjugate σ (a • x) ∈ U
    rw [conjugate_smul]
    exact U.toSubmodule.smul_mem _ hx
  lie_mem := by
    intro x v hv
    change conjugate σ ⁅x,v⁆ ∈ U
    rw [conjugate_lie]
    exact U.lie_mem hv

/-- Conjugation preserves all order properties of invariant subspaces. -/
def conjugateOrderIso (σ : K ≃ₐ[k] K) :
    LieSubmodule K (K ⊗[k] L) (K ⊗[k] V) ≃o LieSubmodule K (K ⊗[k] L) (K ⊗[k] V) where
  toFun := conjugateSubmodule σ
  invFun := conjugateSubmodule σ.symm
  left_inv U := by
    ext x
    change conjugate σ (conjugate σ.symm x) ∈ U ↔ _
    rw [conjugate_apply_symm]
  right_inv U := by
    ext x
    change conjugate σ.symm (conjugate σ x) ∈ U ↔ _
    rw [conjugate_symm_apply]
  map_rel_iff' := by
    intro U W
    constructor
    · intro h x hx
      have h' : conjugate σ (conjugate σ.symm x) ∈ W :=
        h (show conjugate σ.symm x ∈ conjugateSubmodule σ U by
          change conjugate σ (conjugate σ.symm x) ∈ U
          rwa [conjugate_apply_symm])
      rwa [conjugate_apply_symm] at h'
    · exact fun h _ hx => h hx

/-- The socle of a scalar extension is Galois stable. -/
theorem conjugate_mem_lieSocle (σ : K ≃ₐ[k] K) (x : K ⊗[k] V)
    (hx : x ∈ lieSocle K (K ⊗[k] L) (K ⊗[k] V)) :
    conjugate σ x ∈ lieSocle K (K ⊗[k] L) (K ⊗[k] V) := by
  let e := conjugateOrderIso (V := V) (L := L) σ
  let S := lieSocle K (K ⊗[k] L) (K ⊗[k] V)
  have le : S ≤ e S := by
    apply sSup_le
    intro U hu
    apply e.symm_apply_le.mp
    exact le_sSup ((e.symm.isAtom_iff U).mpr hu)
  exact le hx

variable (k K L V) [FiniteDimensional k V] [IsGalois k K]

/-- An irreducible Lie module becomes completely reducible after a Galois extension. -/
theorem completelyReducible_baseChange_of_simple [IsIrreducible k L V] :
    ComplementedLattice (LieSubmodule K (K ⊗[k] L) (K ⊗[k] V)) := by
  have := nontrivial_of_isIrreducible k L V
  let S := lieSocle K (K ⊗[k] L) (K ⊗[k] V)
  have nz : S.toSubmodule ≠ ⊥ := by
    have : Nontrivial (K ⊗[k] V) := Module.nontrivial_of_finrank_pos (R := K)
      (by rw [Module.finrank_baseChange]; exact Module.finrank_pos)
    obtain ⟨U,hu,-⟩ := (eq_bot_or_exists_atom_le
      (⊤ : LieSubmodule K (K ⊗[k] L) (K ⊗[k] V))).resolve_left top_ne_bot
    have le : U ≤ S := le_sSup hu
    intro bot
    have z : S = ⊥ := (LieSubmodule.toSubmodule_inj _ _).mp bot
    exact hu.1 (eq_bot_iff.mpr (z ▸ le))
  obtain ⟨v,nv,hv⟩ := exists_nonzero_tmul S.toSubmodule nz
    (fun σ x => conjugate_mem_lieSocle (L := L) σ x)
  let i := TensorProduct.mk k K V 1
  let U : LieSubmodule k L V :=
    { toSubmodule := (S.toSubmodule.restrictScalars k).comap i
      lie_mem := by
        intro x w hw
        change (1 : K) ⊗ₜ[k] ⁅x,w⁆ ∈ S
        have h := S.lie_mem (x := (1 : K) ⊗ₜ[k] x)
          (show (1 : K) ⊗ₜ[k] w ∈ S from hw)
        simpa using h }
  have full : U = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top U).resolve_left (by
    intro e
    have : v ∈ U := hv
    rw [e,LieSubmodule.mem_bot] at this
    exact nv this)
  apply complementedLattice_of_sSup_atoms_eq_top
  change S = ⊤
  apply top_unique
  intro w hw
  clear hw
  induction w using TensorProduct.inductionOn with
  | add w z hw hz => exact S.toSubmodule.add_mem hw hz
  | tmul a w =>
    have hw : (1 : K) ⊗ₜ[k] w ∈ S := show w ∈ U by rw [full]; exact LieSubmodule.mem_top _
    simpa [TensorProduct.smul_tmul'] using S.toSubmodule.smul_mem a hw

/-- The inclusion of a subrepresentation extends as an equivariant map. -/
def baseChangeInclusion (U : LieSubmodule k L V) :
    K ⊗[k] U →ₗ⁅K,K ⊗[k] L⁆ K ⊗[k] V where
  toLinearMap := U.toSubmodule.subtype.baseChange K
  map_lie' := by
    intro x m
    let f : K ⊗[k] U →ₗ[K] K ⊗[k] V := U.toSubmodule.subtype.baseChange K
    change f ⁅x,m⁆ = ⁅x,f m⁆
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [add_lie x y m,map_add,hx,hy,add_lie x y (f m)]
    | tmul a x =>
      induction m using TensorProduct.inductionOn with
      | add m n hm hn => rw [lie_add,map_add,map_add,lie_add,hm,hn]
      | tmul b m => rfl

/-- Galois scalar extension preserves complete reducibility. -/
theorem completelyReducible_baseChange [ComplementedLattice (LieSubmodule k L V)] :
    ComplementedLattice (LieSubmodule K (K ⊗[k] L) (K ⊗[k] V)) := by
  let S := lieSocle K (K ⊗[k] L) (K ⊗[k] V)
  let i := TensorProduct.mk k K V 1
  let N := (S.toSubmodule.restrictScalars k).comap i
  have full : N = ⊤ := by
    apply subspace_eq_top_of_contains_atoms (L := L)
    intro U hu x hx
    have := irreducible_of_isAtom hu
    have := completelyReducible_baseChange_of_simple k K L U
    exact map_mem_lieSocle (baseChangeInclusion k K L V U) ((1 : K) ⊗ₜ[k] (⟨x,hx⟩ : U))
  apply complementedLattice_of_sSup_atoms_eq_top
  change S = ⊤
  apply top_unique
  intro w hw
  clear hw
  induction w using TensorProduct.inductionOn with
  | add w z hw hz => exact S.toSubmodule.add_mem hw hz
  | tmul a w =>
    have hw : (1 : K) ⊗ₜ[k] w ∈ S := show w ∈ N by rw [full]; exact Submodule.mem_top
    simpa [TensorProduct.smul_tmul'] using S.toSubmodule.smul_mem a hw

end CatLib.LieTheory
