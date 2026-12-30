/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneProduct.Variables
public import CatLib.TensorCategory.Deligne.PurePairs
public import CatLib.TensorCategory.UnitScalar

/-! # Fully faithful inclusions of the factors of a matrix product

For each inclusion only the opposite unit has to have scalar
endomorphisms. Neither category needs to be semisimple.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.DeligneTensorProduct
universe v
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] (C D : Type*) [Category.{v} C] [Category.{v} D]
  [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]

local notation "L" => LinearTensorProduct k C D
local notation "Q" => FusionProduct k C D

section
variable [MonoidalCategory D]

/-- The inclusion `X ↦ X ⊠ 𝟙`. -/
abbrev leftFactor : C ⥤ Q :=
  (Prod.sectL C (𝟙_ D) ⋙ LinearTensorProduct.exterior k C D) ⋙ Mat_.embedding L

variable [h : HasScalarEnd k (𝟙_ D)]

/-- The left inclusion is full even before passing to the additive envelope. -/
instance leftPureFull : (Prod.sectL C (𝟙_ D) ⋙ LinearTensorProduct.exterior k C D).Full := by
  let : (leftFactor k C D).Full :=
    (isDeligneProduct_purePairs k C D).full_fstFunctor h.exists_smul
  exact Functor.Full.of_comp_faithful _ (Mat_.embedding L)

/-- Full faithfulness of `X ↦ X ⊠ 𝟙`. -/
def leftFullyFaithful : (leftFactor k C D).FullyFaithful := by
  let : (leftFactor k C D).Faithful :=
    (isDeligneProduct_purePairs k C D).faithful_fstFunctor h.id_ne_zero
  exact Functor.FullyFaithful.ofFullyFaithful _

end

section
variable [MonoidalCategory C]

/-- The inclusion `Y ↦ 𝟙 ⊠ Y`. -/
abbrev rightFactor : D ⥤ Q :=
  (Prod.sectR (𝟙_ C) D ⋙ LinearTensorProduct.exterior k C D) ⋙ Mat_.embedding L

variable [h : HasScalarEnd k (𝟙_ C)]

/-- The right inclusion is full even before passing to the additive envelope. -/
instance rightPureFull : (Prod.sectR (𝟙_ C) D ⋙ LinearTensorProduct.exterior k C D).Full := by
  let : (rightFactor k C D).Full :=
    (isDeligneProduct_purePairs k C D).full_sndFunctor h.exists_smul
  exact Functor.Full.of_comp_faithful _ (Mat_.embedding L)

/-- Full faithfulness of `Y ↦ 𝟙 ⊠ Y`. -/
def rightFullyFaithful : (rightFactor k C D).FullyFaithful := by
  let : (rightFactor k C D).Faithful :=
    (isDeligneProduct_purePairs k C D).faithful_sndFunctor h.id_ne_zero
  exact Functor.FullyFaithful.ofFullyFaithful _

end

end CatLib.DeligneTensorProduct
