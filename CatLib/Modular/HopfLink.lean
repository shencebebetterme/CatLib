/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.FusionDuality
public import CatLib.TensorCategory.Ribbon.Basic

/-! # The handle object and the orientation of the Hopf link -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-- For finite simple representatives `V`, the object `H` sums `V i ⊗ (V i)ᘁ`
over the labels. Its endomorphisms in §3.1 are matrices of categorical morphisms. -/
def handleObject {I C : Type*} [Fintype I] [Category* C] [HasZeroMorphisms C] [HasFiniteBiproducts C]
    [MonoidalCategory C] [RigidCategory C] (V : I → C) : C :=
  ⨁ fun i => V i ⊗ (V i)ᘁ

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [IsFusionCategory k C] [BraidedCategory C]

/-- The unnormalized matrix of BK (3.1.1). Relative to EGNO the direction of the first
loop is reversed, so its color in the positive double-braiding trace is the dual of `i`. -/
def hopfLinkMatrix (r : RibbonStructure C) : Matrix (SimpleClass C) (SimpleClass C) k :=
  (r.sMatrix k).submatrix (fusionDualClass k) id

/-- Reversing the orientation of one link component permutes the rows by duality.
Consequently `r` is modular precisely when the BK matrix is invertible. -/
theorem hopfLinkMatrix_isUnit_iff (r : RibbonStructure C) [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass C)] :
    IsUnit (hopfLinkMatrix k r) ↔ IsUnit (r.sMatrix k) := by
  let dual := (fusionDualClass_involutive (C := C) k).toPerm _
  exact Matrix.isUnit_submatrix_equiv dual (Equiv.refl _)

/-- For distinct summands `i,j` of a biproduct of `V`, any endomorphism `f`
commuting with the projection onto the `j` summand has zero block from `i` to `j`.
In Theorem 3.1.16 a nonzero block exchanging distinct dual labels therefore
obstructs centrality in the full endomorphism ring of the handle object. -/
theorem offDiagonal_zero_of_commute_projection {J A : Type*} [Category* A] [HasZeroMorphisms A]
    (V : J → A) [HasBiproduct V] (f : (⨁ V) ⟶ ⨁ V) {i j : J} (hne : i ≠ j)
    (comm : f ≫ (biproduct.π V j ≫ biproduct.ι V j) = (biproduct.π V j ≫ biproduct.ι V j) ≫ f) :
    biproduct.ι V i ≫ f ≫ biproduct.π V j = 0 := by
  have block := congrArg (fun g => biproduct.ι V i ≫ g ≫ biproduct.π V j) comm
  simpa only [Category.assoc, biproduct.ι_π_self, Category.comp_id,
    biproduct.ι_π_ne_assoc _ hne, zero_comp] using block

end CatLib
