/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:24:54 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.ExtendedMatrices
public import CatLib.AlgebraicGeometry.MatrixDescent.Global

/-! # A tensor functor as a diagram of structure matrices

Choose arbitrary bases. A tensor isomorphism between two scalar
extensions intertwines all the resulting matrices, including those
of the unit and the tensor constraints.
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka.StructureMatrices

open CategoryTheory MonoidalCategory Module Functor.LaxMonoidal
open Affine.MatrixDescent FieldExtension
set_option backward.isDefEq.respectTransparency false
universe u

variable {K L : Type u} [Field K] [Field L] {C : Type*} [Category* C]
    {d : C → ℕ} {F : C ⥤ ModuleCat.{u} K} (b : ∀ X, Basis (Fin (d X)) K (F.obj X))

/-- Matrix of a linear map between two fibers, including an ordinary
arrow of the source category or the parity operator. -/
def arrow (X Y : C) (f : F.obj X ⟶ F.obj Y) : Arrow d K :=
  ⟨.single X,.single Y,LinearMap.toMatrix (b X) (b Y) f.hom⟩

variable [MonoidalCategory C] [F.Monoidal]

def unit : Arrow d K :=
  ⟨.unit,.single (𝟙_ C),LinearMap.toMatrix (Basis.singleton Unit K) (b (𝟙_ C)) (ε F).hom⟩

def tensor (X Y : C) : Arrow d K :=
  ⟨.pair X Y,.single (X ⊗ Y),LinearMap.toMatrix ((b X).tensorProduct (b Y))
    (b (X ⊗ Y)) (μ F X Y).hom⟩

variable {σ τ : K →+* L}
    (e : F ⋙ ModuleCat.extendScalars σ ≅ F ⋙ ModuleCat.extendScalars τ)

def compare : Frames d L := fun X => comparisonMatrix σ (b X) τ (e.app X)

omit [MonoidalCategory C] [F.Monoidal] in
theorem intertwines_arrow (X Y : C) (f : F.obj X ⟶ F.obj Y)
    (h : (ModuleCat.extendScalars σ).map f ≫ e.hom.app Y =
      e.hom.app X ≫ (ModuleCat.extendScalars τ).map f) :
    (arrow b X Y f).Intertwines σ τ (compare b e) := by
  let B (s : K →+* L) (Z : C) := basis s (b Z)
  change LinearMap.toMatrix (B σ Y) (B τ Y) (e.hom.app Y).hom *
      (LinearMap.toMatrix (b X) (b Y) f.hom).map σ =
    (LinearMap.toMatrix (b X) (b Y) f.hom).map τ *
      LinearMap.toMatrix (B σ X) (B τ X) (e.hom.app X).hom
  erw [← map_matrix,← map_matrix,← LinearMap.toMatrix_comp,← LinearMap.toMatrix_comp,
    ← ModuleCat.hom_comp,← ModuleCat.hom_comp,h]

variable [e.hom.IsMonoidal]

theorem intertwines_unit : (unit b).Intertwines σ τ (compare b e) := by
  let A (s : K →+* L) := basis s (b (𝟙_ C))
  change LinearMap.toMatrix (A σ) (A τ) (e.hom.app (𝟙_ C)).hom *
      (LinearMap.toMatrix (Basis.singleton Unit K) (b (𝟙_ C)) (ε F).hom).map σ =
    (LinearMap.toMatrix (Basis.singleton Unit K) (b (𝟙_ C)) (ε F).hom).map τ * (1 : Matrix Unit Unit L)
  erw [Matrix.mul_one, ← unit_matrix σ F, ← unit_matrix τ F,← LinearMap.toMatrix_comp,
    ← ModuleCat.hom_comp,NatTrans.IsMonoidal.unit]

theorem intertwines_tensor (X Y : C) :
    (tensor b X Y).Intertwines σ τ (compare b e) := by
  let B (s : K →+* L) (Z : C) := basis s (b Z)
  let A := LinearMap.toMatrix ((b X).tensorProduct (b Y)) (b (X ⊗ Y)) (μ F X Y).hom
  let M (Z : C) := LinearMap.toMatrix (B σ Z) (B τ Z) (e.hom.app Z).hom
  change M (X ⊗ Y) * A.map σ = A.map τ * Matrix.kroneckerMap (· * ·) (M X) (M Y)
  have eq := TensorProduct.toMatrix_map (B σ X) (B σ Y) (B τ X) (B τ Y)
    (e.hom.app X).hom (e.hom.app Y).hom
  dsimp only [M,A]
  erw [← eq, ← tensor_matrix σ F,← tensor_matrix τ F,← LinearMap.toMatrix_comp,
    ← LinearMap.toMatrix_comp,← ModuleCat.hom_comp,NatTrans.IsMonoidal.tensor,
    ModuleCat.hom_comp]
  rfl

end CatLib.Tannaka.StructureMatrices
