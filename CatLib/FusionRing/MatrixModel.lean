/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:59:07 +08:00
-/
module

public import CatLib.FusionRing.IrreducibleMatrix
public import Mathlib.Algebra.Algebra.Hom.Rat

/-! # Transfer of a cyclotomic realization

To construct a cyclotomic basis it suffices to find matrices with the
correct traces over a finite cyclotomic field. The given representation
is identified with the resulting one by equal-trace conjugacy.
-/

@[expose] public section
noncomputable section
namespace CatLib.ActionSpan
open Module
open scoped Matrix IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {A : Type*} [Ring A] {L : Type*} [Field L] [CharZero L]
    {F : Type*} [Field F] [CharZero F]

theorem map_mem_simple (f : F →+* L) {x u : F} (h : x ∈ ℚ⟮u⟯) : f x ∈ ℚ⟮f u⟯ := by
  have e : (ℚ⟮u⟯).map f.toRatAlgHom = ℚ⟮f u⟯ := by
    rw [IntermediateField.adjoin_map,Set.image_singleton,RingHom.toRatAlgHom_apply]
  rw [← e]
  exact ⟨x,h,rfl⟩

variable [IsAlgClosed L] {V : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    [Nontrivial V] (ρ : A →+* End L V)
    (irr : ∀ U : Submodule L V, (∀ a : A, ∀ v ∈ U, ρ a v ∈ U) → U = ⊥ ∨ U = ⊤)

include irr in
theorem basis_of_matrix_model {n : ℕ} (M : A →+* Matrix (Fin n) (Fin n) F) (f : F →+* L)
    (ht : ∀ a, f (M a).trace = LinearMap.trace L V (ρ a)) {u : F}
    (coeff : ∀ a i j, M a i j ∈ ℚ⟮u⟯) :
    ∃ b : Basis (Fin (finrank L V)) L V,
      ∀ a i j, LinearMap.toMatrix b b (ρ a) i j ∈ ℚ⟮f u⟯ := by
  let σ := matrixAction (f.mapMatrix.comp M)
  have tr (a : A) : LinearMap.trace L V (ρ a) = LinearMap.trace L _ (σ a) := by
    change _ = LinearMap.trace L _ ((M a).map f).toLin'
    rw [Matrix.trace_toLin'_eq, ← AddMonoidHom.map_trace]
    exact (ht a).symm
  obtain ⟨e,he⟩ := equiv_of_trace ρ σ irr tr
  have dim : n = finrank L V := by simpa using e.symm.finrank_eq
  let r := finCongr dim
  let b := Pi.basisFun L (Fin n)
  refine ⟨(b.map e.symm).reindex r, fun a i j => ?_⟩
  rw [LinearMap.toMatrix_apply, Basis.repr_reindex_apply, Basis.reindex_apply, Basis.map_apply]
  change b.repr (e (ρ a (e.symm _))) _ ∈ _
  rw [he, e.apply_symm_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  change (((M a).map f) *ᵥ Pi.single (r.symm j) 1) (r.symm i) ∈ _
  rw [Matrix.mulVec_single_one,Matrix.col_apply]
  exact map_mem_simple f (coeff _ _ _)

end CatLib.ActionSpan
