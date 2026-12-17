/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:11:00 +08:00
-/
module

public import CatLib.FusionRing.IrreducibleMatrix
public import Mathlib.RepresentationTheory.Basic

/-! # Matrices from semilinear fixed points

If the vectors fixed by a semilinear action span the space, then any
commuting matrix representation admits a basis with all entries in the
fixed field. The change of basis preserves the character.
-/

@[expose] public section
noncomputable section
namespace CatLib.ActionSpan
open Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {A : Type*} [Ring A] {L : Type*} [Field L]
    {I : Type*} [Fintype I] [DecidableEq I]
    {G : Type*} [Group G] [MulSemiringAction G L]

theorem fixed_matrix (M : A →+* Matrix I I L) (τ : Representation ℤ G (I → L))
    (semilin : ∀ g (c : L) v, τ g (c • v) = (g • c) • τ g v)
    (inter : ∀ g a v, τ g (matrixAction M a v) = matrixAction M a (τ g v))
    (span : ⊤ ≤ Submodule.span L {v | ∀ g, τ g v = v}) :
    ∃ N : A →+* Matrix I I L, (∀ a, (N a).trace = (M a).trace) ∧
      (∀ a i j (g : G), g • N a i j = N a i j) := by
  let b₀ := Basis.ofSpan span
  let b := b₀.reindex (b₀.indexEquiv (Pi.basisFun L I))
  have fixed (i : I) (g : G) : τ g (b i) = b i := by
    unfold b
    rw [Basis.reindex_apply]
    exact Basis.ofSpan_subset span ⟨_,rfl⟩ g
  have coord (x : I → L) (hx : ∀ g, τ g x = x) (g : G) (i : I) :
      g • b.repr x i = b.repr x i := by
    have e := congrArg (τ g) (b.sum_repr x)
    simp only [map_sum,semilin,fixed,hx] at e
    have eq := b.repr_sum_self (fun j => g • b.repr x j)
    rw [e] at eq
    exact (congrFun eq i).symm
  let N := (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toRingHom.comp (matrixAction M)
  refine ⟨N,fun a => ?_,fun a i j g => ?_⟩
  · change (LinearMap.toMatrix b b (M a).toLin').trace = (M a).trace
    rw [← LinearMap.trace_eq_matrix_trace L b, Matrix.trace_toLin'_eq]
  · change g • LinearMap.toMatrix b b (matrixAction M a) i j =
      LinearMap.toMatrix b b (matrixAction M a) i j
    rw [LinearMap.toMatrix_apply]
    exact coord _ (fun s => by rw [inter,fixed]) g i

end CatLib.ActionSpan
