/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:21:45 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.Decomposition
public import CatLib.FusionCategory.Deligne.BraidedLift
public import CatLib.FusionCategory.Deligne.Nondegenerate
public import CatLib.FusionCategory.Dimension.Deligne
public import CatLib.FusionCategory.Witt.Presentation

/-! # Extending scalars from Vec to sVec

If `X` is nondegenerate, the transparent objects of `X ⊠ sVec` are precisely
its right-hand factor. More generally a realization of `X` inside a slightly
degenerate `Z` with centralizer `sVec` gives a braided equivalence
`X ⊠ sVec ≃ Z`. See Davydov–Nikshych–Ostrik, §5.3.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open scoped TensorProduct
namespace CatLib
open DeligneTensorProduct
universe u
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory productBraiding
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

namespace DeligneTensorProduct
variable (k : Type u) [Field k] [IsAlgClosed k] (C D : Type (u+1)) [Category.{u} C] [Category.{u} D]
  [BraidedFusionCategory k C] [BraidedFusionCategory k D]
local notation "L" => LinearTensorProduct k C D

omit [IsAlgClosed k] in
/-- Every transparent object of the second factor remains transparent under
the unit slice `V ↦ 𝟙 ⊠ V`. -/
theorem rightFactor_transparent (V : D) (h : ∀ Y, Centralizes V Y)
    (W : FusionProduct k C D) : Centralizes ((rightFactor k C D).obj V) W := by
  have pure (U : L) : Centralizes ((rightFactor k C D).obj V) ((Mat_.embedding L).obj U) := by
    apply (centralizes_map_iff (Mat_.embedding L) (⟨𝟙_ C,V⟩ : L) U).mpr
    exact congrArg₂ (TensorProduct.tmul k)
      (show (β_ (𝟙_ C) U.left).hom ≫ (β_ _ _).hom = 𝟙 _ from Centralizes.unit_left U.left)
      (show (β_ V U.right).hom ≫ (β_ _ _).hom = 𝟙 _ from h U.right)
  exact (Centralizes.biproduct_right (fun i => (Mat_.embedding L).obj (W.X i))
    (fun i => pure (W.X i))).of_mono_right (Mat_.isoBiproductEmbedding W).hom

end DeligneTensorProduct

namespace Witt.Model
variable (X : Witt.Model k)

/-- The concrete slightly degenerate category `X ⊠ sVec`, with its original
componentwise tensor structure and the Koszul symmetry in the second factor. -/
abbrev tensorSVec : SuperWitt.Model k where
  C := FusionProduct k X.C (SVec k)
  fusion := BraidedFusionCategory.ofExisting k _
  base := {
    F := rightFactor k X.C (SVec k)
    ff := rightFullyFaithful k X.C (SVec k)
    transparent := fun W => by
      constructor
      · rintro ⟨V,⟨e⟩⟩ U
        exact ((rightFactor_transparent k X.C (SVec k) V
          (SymmetricCategory.symmetry V) U).symm.of_mono_right e.inv).symm
      · intro h
        exact (right_essImage_iff k X.C (SVec k) X.nd W).mpr (fun U => (h _).symm) }

/-- The left factor of the extension `X ⊠ sVec`. -/
abbrev tensorSVecInclusion : LinearBraidedEmbedding k X.C X.tensorSVec.C where
  F := leftFactor k X.C (SVec k)
  ff := leftFullyFaithful k X.C (SVec k)

/-- Scalar extension doubles the FP dimension. -/
theorem tensorSVec_fpDim : fusionGlobalFPDim (C := X.tensorSVec.C) k =
    fusionGlobalFPDim (C := X.C) k * 2 :=
  (DeligneTensorProduct.globalFPDim (ofFusion k X.C (SVec k))).trans
    (congrArg (_ * ·) (SVec.globalFPDim k))

/-- Centralizing the left slice of `X ⊠ sVec` detects the symmetric center. -/
theorem tensorSVec_test (W : X.tensorSVec.C) :
    X.tensorSVec.base.F.essImage W ↔ ∀ V, Centralizes (X.tensorSVecInclusion.F.obj V) W :=
  right_essImage_iff k X.C (SVec k) X.nd W

end Witt.Model

namespace SuperWitt
variable {X Y : Witt.Model k} {Z : Model k}

/-- Recognize `X ⊠ sVec` by the centralizer of an embedded nondegenerate factor. -/
def baseChangeEquivalence (j : LinearBraidedEmbedding k X.C Z.C)
    (test : ∀ W, Z.base.F.essImage W ↔ ∀ V, Centralizes (j.F.obj V) W) :
    LinearBraidedEquivalence k X.tensorSVec.C Z.C :=
  FusionImage.braidedEquivalence k j.F Z.base.F j.ff Z.base.ff test X.nd

/-- The scalar extension is functorial for linear braided equivalences. -/
def baseChangeCongr (e : LinearBraidedEquivalence k X.C Y.C) :
    LinearBraidedEquivalence k X.tensorSVec.C Y.tensorSVec.C := by
  let j : LinearBraidedEmbedding k X.C Y.C :=
    { F := e.equiv.functor, ff := e.equiv.fullyFaithfulFunctor }
  apply baseChangeEquivalence (j.trans Y.tensorSVecInclusion)
  intro W
  rw [Y.tensorSVec_test]
  refine ⟨fun h V => h (j.F.obj V), fun h V => ?_⟩
  exact ((h (e.equiv.inverse.obj V)).symm.of_mono_right
    (Y.tensorSVecInclusion.F.map (e.equiv.counitIso.app V).inv)).symm

end SuperWitt
end CatLib
