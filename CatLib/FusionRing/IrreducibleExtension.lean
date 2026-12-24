/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:39:42 +08:00
-/
module

public import CatLib.FusionRing.IrreducibleMatrix

/-! # Irreducibility after extending an algebraically closed field

The matrix units lie in the linear span of the given action by density.
Extending scalars preserves their action on any invariant subspace, so
every nonzero invariant subspace contains the entire coordinate basis.
-/

@[expose] public section
noncomputable section
namespace CatLib.ActionSpan
open Module Matrix
open scoped Matrix
set_option backward.isDefEq.respectTransparency false
variable {A F L I : Type*} [Ring A] [Field F] [IsAlgClosed F] [Field L]
    [Fintype I] [DecidableEq I] [Nonempty I] (M : A →+* Matrix I I F)

/-- Irreducibility of an action by matrices over an algebraically closed
field persists under an arbitrary embedding into another field. -/
theorem irreducible_map (f : F →+* L)
    (irr : ∀ U : Submodule F (I → F),
      (∀ a : A, ∀ v ∈ U, matrixAction M a v ∈ U) → U = ⊥ ∨ U = ⊤)
    (W : Submodule L (I → L))
    (stable : ∀ a : A, ∀ w ∈ W, matrixAction (f.mapMatrix.comp M) a w ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases z : W = ⊥
  · exact .inl z
  obtain ⟨w, hw, nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! h
    exact nw (funext h)
  have mem (B : Matrix I I F) : (B.map f) *ᵥ w ∈ W := by
    have h := dense (matrixAction M) irr
      (show B.toLin' ∈ (⊤ : Submodule F (End F (I → F))) from trivial)
    rw [← LinearMap.toMatrix'_toLin' B]
    generalize B.toLin' = T at h ⊢
    induction h using Submodule.span_induction with
    | mem T a =>
      obtain ⟨a,rfl⟩ := a
      change ((LinearMap.toMatrix' (M a).toLin').map f) *ᵥ w ∈ W
      rw [LinearMap.toMatrix'_toLin']
      exact stable a w hw
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, ← RingHom.mapMatrix_apply, map_add, add_mulVec]
      exact W.add_mem hx hy
    | smul c x _ hx =>
      rw [map_smul, Matrix.map_smul' f _ _ (map_mul f), smul_mulVec]
      exact W.smul_mem _ hx
  right
  apply top_unique
  intro v _
  rw [← Finset.univ_sum_single v]
  apply Submodule.sum_mem
  intro i _
  have m := mem (single i j 1)
  rw [Matrix.map_single, map_one, single_mulVec_eq, one_mul] at m
  have h := W.smul_mem (v i / w j) m
  rwa [smul_smul, div_mul_cancel₀ _ hj, ← Pi.single_smul', smul_eq_mul, mul_one] at h

end CatLib.ActionSpan
