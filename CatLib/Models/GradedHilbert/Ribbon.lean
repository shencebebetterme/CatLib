/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:21:00 +08:00
-/
module

public import CatLib.Models.GradedHilbert.TensorProduct
public import CatLib.FusionCategory.FusionChannels.Ribbon

/-! # Unitary crossings and twists on graded Hilbert spaces

A crossing permutes two orthonormal bases and multiplies by the channel
coefficient. A degree twist is diagonal in every homogeneous basis.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib.FusionChannels
open scoped Classical Matrix
namespace CatLib.GradedHilbert

variable {I : Type} [Fintype I] [DecidableEq I] (N : FusionChannels I)
    (symm : ∀ a b c, N.allows a b c = N.allows b a c)

include symm in
/-- The matrix coefficient of a crossing in the tensor-product basis. -/
private theorem crossing_entry (R : I → I → I → ℂ) (X Y : GradedHilbert I)
    {a b u v c : I} (h : N.allows a b c) (h' : N.allows u v c)
    (i : X.index a) (j : Y.index b) (s : Y.index u) (t : X.index v) :
    block (InducedCategory.homMk (N.crossingHom R X.obj Y.obj) :
        tensor N X Y ⟶ tensor N Y X) c ⟨⟨(u,v),h'⟩,s,t⟩ ⟨⟨(a,b),h⟩,i,j⟩ =
      R a b c * (coord Y (Y.basis b j) s * coord X (X.basis a i) t) := by
  rw [block_apply, tensor_basis]
  change ((tensor N Y X).basis c).repr
    (component (N.crossingHom R X.obj Y.obj) c
      (N.pure X.obj Y.obj a b c (X.basis a i) (Y.basis b j))) _ = _
  rw [N.crossingHom_pure symm, map_smul]
  change R a b c * _ = _
  rw [tensor_repr_pure]

include symm in
/-- Unimodular crossing coefficients give unitary braidings on all graded sums. -/
theorem dagger_crossing (R : I → I → I → ℂ)
    (phase : ∀ a b c, N.allows a b c → star (R a b c) = (R a b c)⁻¹)
    (X Y : GradedHilbert I) :
    dagger (InducedCategory.homMk (N.crossingHom R X.obj Y.obj) :
        tensor N X Y ⟶ tensor N Y X) =
      InducedCategory.homMk (N.crossingHom (fun b a c => (R a b c)⁻¹) Y.obj X.obj) := by
  apply block_ext
  intro c
  ext ⟨⟨⟨a,b⟩,h⟩,i,j⟩ ⟨⟨⟨u,v⟩,h'⟩,s,t⟩
  rw [block_dagger, Matrix.conjTranspose_apply, crossing_entry N symm R X Y,
    crossing_entry N symm _ Y X]
  simp only [coord_basis, star_mul', phase _ _ _ h]
  by_cases hi : (⟨a,i⟩ : Σ l, X.index l) = ⟨v,t⟩
  · cases hi
    by_cases hj : (⟨b,j⟩ : Σ l, Y.index l) = ⟨u,s⟩
    · cases hj
      simp
    · simp [hj, Ne.symm hj]
  · simp [hi, Ne.symm hi]

variable {N}

omit [Fintype I] [DecidableEq I] in
/-- The adjoint of a diagonal morphism conjugates its component scalars. -/
theorem dagger_scaleDegrees (t : I → ℂ) (X : GradedHilbert I) :
    dagger (InducedCategory.homMk (scaleDegrees t X.obj) : X ⟶ X) =
      InducedCategory.homMk (scaleDegrees (fun a => star (t a)) X.obj) := by
  classical
  apply block_ext
  intro a
  ext i j
  rw [block_dagger, Matrix.conjTranspose_apply, block_apply, block_apply]
  change star (((X.basis a).repr (t a • X.basis a i)) j) =
    ((X.basis a).repr (star (t a) • X.basis a j)) i
  by_cases h : i = j <;> simp [h, eq_comm]

end CatLib.GradedHilbert
