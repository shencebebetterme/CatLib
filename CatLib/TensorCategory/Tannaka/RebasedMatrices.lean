/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:25:44 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.StructureMatrices

/-! # A frame from diagram descent specifies actual bases -/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka.StructureMatrices

open CategoryTheory MonoidalCategory Module Functor.LaxMonoidal
open Affine.MatrixDescent FieldExtension
set_option backward.isDefEq.respectTransparency false
universe u

variable {K L : Type u} [Field K] [Field L] {C : Type*} [Category* C]
    {d : C → ℕ} {F : C ⥤ ModuleCat.{u} K} (b : ∀ X, Basis (Fin (d X)) K (F.obj X))

variable (f : Frames d K)

/-- Transport on vectors, inverse to the transformation of coordinates. -/
def transport (X : C) : F.obj X ≃ₗ[K] F.obj X :=
  Matrix.toLinOfInv (b X) (b X) (f X).inv_val (f X).val_inv

/-- The new basis has the columns of the inverse transition matrix. -/
def rebase (X : C) := (b X).map (transport b f X)

theorem matrix_transport (X : C) :
    LinearMap.toMatrix (b X) (b X) (transport b f X).toLinearMap = ((f X)⁻¹).val :=
  (LinearMap.toMatrix (b X) (b X)).apply_symm_apply _

theorem matrix_transport_symm (X : C) :
    LinearMap.toMatrix (b X) (b X) (transport b f X).symm.toLinearMap = (f X).val :=
  (LinearMap.toMatrix (b X) (b X)).apply_symm_apply _

theorem arrow_rebase (X Y : C) (u : F.obj X ⟶ F.obj Y) :
    LinearMap.toMatrix (rebase b f X) (rebase b f Y) u.hom = (arrow b X Y u).change f := by
  rw [rebase,rebase,LinearMap.toMatrix_map_left,LinearMap.toMatrix_map_right,
    LinearMap.toMatrix_comp (b X) (b Y),LinearMap.toMatrix_comp (b X) (b X),
    matrix_transport_symm,matrix_transport,← Matrix.mul_assoc]
  rfl

variable [MonoidalCategory C] [F.Monoidal]

theorem unit_rebase :
    LinearMap.toMatrix (Basis.singleton Unit K) (rebase b f (𝟙_ C)) (ε F).hom =
      (unit b).change f := by
  rw [rebase,LinearMap.toMatrix_map_right,LinearMap.toMatrix_comp _ (b (𝟙_ C)),
    matrix_transport_symm]
  exact (Matrix.mul_one _).symm

theorem tensor_rebase (X Y : C) :
    LinearMap.toMatrix ((rebase b f X).tensorProduct (rebase b f Y))
      (rebase b f (X ⊗ Y)) (μ F X Y).hom = (tensor b X Y).change f := by
  let T := TensorProduct.congr (transport b f X) (transport b f Y)
  let B := (b X).tensorProduct (b Y)
  have eq : (rebase b f X).tensorProduct (rebase b f Y) = B.map T := by
    ext ⟨i,j⟩
    simp [rebase,B,T]
  have m : LinearMap.toMatrix B B T.toLinearMap =
      Matrix.kroneckerMap (· * ·) ((f X)⁻¹).val ((f Y)⁻¹).val := by
    rw [← matrix_transport b f X,← matrix_transport b f Y]
    exact TensorProduct.toMatrix_map _ _ _ _ _ _
  rw [eq,rebase,LinearMap.toMatrix_map_left,LinearMap.toMatrix_map_right,
    LinearMap.toMatrix_comp B (b (X ⊗ Y)),LinearMap.toMatrix_comp B B,
    matrix_transport_symm,m,← Matrix.mul_assoc]
  rfl

end CatLib.Tannaka.StructureMatrices
