/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:17:30 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.MinimalExtension
public import CatLib.FusionCategory.SuperWitt.TransparentSimples
public import CatLib.FusionCategory.Dimension.MugerDecomposition
public import CatLib.FusionCategory.Witt.Uniqueness

/-! # Detecting a split super-modular category by dimension -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {B : SuperWitt.Model k} {X Y : Witt.Model k}

/-- A split super-modular category is a Deligne product with sVec. -/
def Split (B : SuperWitt.Model k) : Prop :=
  ∃ D : Witt.Model k, Nonempty (LinearBraidedEquivalence k D.tensorSVec.C B.C)

/-- A modular subcategory of half the dimension. -/
def Half (B : SuperWitt.Model k) : Prop :=
  ∃ D : Witt.Model k, Nonempty (LinearBraidedEmbedding k D.C B.C) ∧
    fusionGlobalFPDim (C := D.C) k * 2 = fusionGlobalFPDim (C := B.C) k

theorem half_equivalence {D : Witt.Model k} (j : LinearBraidedEmbedding k D.C B.C)
    (dim : fusionGlobalFPDim (C := D.C) k * 2 = fusionGlobalFPDim (C := B.C) k) :
    Nonempty (LinearBraidedEquivalence k D.tensorSVec.C B.C) := by
  let := SimpleClass.fintype k B.C
  let := SimpleClass.fintype k D.C
  let := SimpleClass.fintype k (SVec k)
  let S := FusionImage.classes k j.F j.ff
  let T := FusionImage.classes k B.base.F B.base.ff
  have le : T ≤ S.centralizer := by
    rw [← ClosedSimpleClasses.property_le_iff]
    exact fun W h => (j.centralizer_mem W).mpr fun V =>
      ((B.base.transparent W).mp ((FusionImage.property k B.base.F B.base.ff W).mp h)
        (j.F.obj V)).symm
  have eq : T = S.centralizer := by
    by_contra ne
    have lt := mul_lt_mul_of_pos_left
      (ClosedSimpleClasses.strictMono_fpDim (lt_of_le_of_ne le ne)) S.fpDim_pos
    rw [S.fpDim_mul_centralizer_of_nondegenerate
      (FusionImage.nondegenerate_image k j.F j.ff D.nd)] at lt
    unfold S T at lt
    rw [FusionImage.fpDim,FusionImage.fpDim,SVec.globalFPDim,dim] at lt
    exact lt_irrefl _ lt
  refine ⟨SuperWitt.baseChangeEquivalence j (fun W => ?_)⟩
  rw [← FusionImage.property k B.base.F B.base.ff,← j.centralizer_mem]
  exact iff_of_eq (congrArg (fun A : ClosedSimpleClasses k B.C => A.property W) eq)


theorem split_iff_half : Split B ↔ Half B := by
  constructor
  · rintro ⟨D,⟨e⟩⟩
    let := D.tensorSVec.fusion
    let j : LinearBraidedEmbedding k D.tensorSVec.C B.C :=
      { F := e.equiv.functor, ff := e.equiv.fullyFaithfulFunctor }
    exact ⟨D,⟨D.tensorSVecInclusion.trans j⟩,D.tensorSVec_fpDim.symm.trans
      (fusionGlobalFPDim_equivalence k e.equiv)⟩
  rintro ⟨D,⟨j⟩,dim⟩
  exact ⟨D,half_equivalence j dim⟩

/-- A nondegenerate subcategory of a nondegenerate ambient category
has a complementary nondegenerate factor, retaining the original inclusion. -/
theorem complement (j : LinearBraidedEmbedding k Y.C X.C) :
    ∃ Z : Witt.Model k, ∃ a : LinearBraidedEmbedding k Z.C X.C,
      (∀ W, a.F.essImage W ↔ ∀ V, Centralizes (j.F.obj V) W) ∧
      fusionGlobalFPDim (C := Y.C) k * fusionGlobalFPDim (C := Z.C) k =
        fusionGlobalFPDim (C := X.C) k := by
  let := SimpleClass.fintype k X.C
  let S := (FusionImage.classes k j.F j.ff).centralizer
  let := BraidedFusionCategory.ofExisting k S.Category
  let a : LinearBraidedEmbedding k S.Category X.C :=
    { F := S.property.ι, ff := S.property.fullyFaithfulι }
  have nd := FusionImage.nondegenerate_complement k j.F j.ff a.F a.ff Y.nd X.nd
    j.centralizer_ι_essImage
  let Z := Witt.ofCategory k S.Category nd
  let p : Witt.Product Y Z X :=
    { F := j.F, G := a.F, ff := j.ff, gg := a.ff, centralizer := j.centralizer_ι_essImage }
  exact ⟨Z,a,j.centralizer_ι_essImage,p.globalFPDim⟩

end CatLib.Fermionic
