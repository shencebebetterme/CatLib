/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:24:26 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.Factors
public import CatLib.FusionCategory.EssentialImage
public import CatLib.FusionCategory.Dimension.ExteriorProduct

/-! # Squared norms and intrinsic dimensions of Deligne products

For the matrix model of the Deligne product we factor the exterior pair
through the two monoidal embeddings. They preserve the two cup–cap scalars.
Neither a braiding nor a pivotal structure is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory DeligneTensorProduct FusionCenter
attribute [local instance] fusionProductCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u

variable (k : Type u) [Field k] [IsAlgClosed k]
    (C D : Type (u+1)) [Category.{u} C] [Category.{u} D] [FusionCategory k C] [FusionCategory k D]

local notation "Q" => FusionProduct k C D

/-- Index the simples of `C ⊠ D` by pairs of simple classes, in the original
universes of the categories. -/
def pairClasses : SimpleClass C × SimpleClass D ≃ SimpleClass Q :=
  let c := labelEquiv k C
  let d := labelEquiv k D
  (c.symm.prodCongr d.symm).trans
    (simpleEquiv c d (split_of_isAlgClosed C k) (split_of_isAlgClosed D k)
      (IsMultifusionCategory.semisimple (k := k)) (IsMultifusionCategory.semisimple (k := k))
      (ofFusion k C D))

/-- The representative labelled by `(i,j)` is isomorphic to
`(i ⊠ 𝟙) ⊗ (𝟙 ⊠ j)`. -/
def pairClassesRepIso (i : SimpleClass C) (j : SimpleClass D) :
    (pairClasses k C D (i,j)).rep ≅
      (leftFactor k C D).obj i.rep ⊗ (rightFactor k C D).obj j.rep := by
  let c := labelEquiv k C
  let d := labelEquiv k D
  let T := purePairs k C D
  let a : (c (c.symm i)).rep ≅ i.rep := eqToIso (congrArg SimpleClass.rep (c.apply_symm_apply i))
  let b : (d (d.symm j)).rep ≅ j.rep := eqToIso (congrArg SimpleClass.rep (d.apply_symm_apply j))
  exact simpleEquivRepIso c d (split_of_isAlgClosed C k) (split_of_isAlgClosed D k)
    (IsMultifusionCategory.semisimple (k := k)) (IsMultifusionCategory.semisimple (k := k))
    (ofFusion k C D) (c.symm i,d.symm j) ≪≫ (ofFusionExteriorIso k C D).app _ ≪≫
    T.mapIso ((a ≪≫ (ρ_ i.rep).symm).prod (b ≪≫ (λ_ j.rep).symm)) ≪≫
    (Functor.Monoidal.μIso T (i.rep, 𝟙_ D) (𝟙_ C, j.rep)).symm

variable {C D}

/-- On a pure pair of simple objects, `|X ⊠ Y|² = |X|² * |Y|²`. -/
theorem squaredNorm_pair (i : SimpleClass C) (j : SimpleClass D)
    (s : i.rep ≅ (doubleDual C).obj i.rep) (t : j.rep ≅ (doubleDual D).obj j.rep)
    (w : ∀ l : SimpleClass Q, l.rep ≅ (doubleDual Q).obj l.rep) :
    squaredNormOfIso k (w (pairClasses k C D (i,j))) =
      squaredNormOfIso k s * squaredNormOfIso k t :=
  squaredNormOfIso_pair k (leftFactor k C D) (rightFactor k C D)
    (FusionImage.simple k (leftFactor k C D) (leftFullyFaithful k C D) i.rep)
    (FusionImage.simple k (rightFactor k C D) (rightFullyFaithful k C D) j.rep)
    (pairClassesRepIso k C D i j) s t (w (pairClasses k C D (i,j)))

/-- The intrinsic global dimension is multiplicative:
`dim(C ⊠ D) = dim(C) * dim(D)`. -/
theorem categoricalDim_deligne
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (t : ∀ j : SimpleClass D, j.rep ≅ (doubleDual D).obj j.rep)
    (w : ∀ l : SimpleClass Q, l.rep ≅ (doubleDual Q).obj l.rep) :
    categoricalDimOfIso k w = categoricalDimOfIso k s * categoricalDimOfIso k t :=
  categoricalDimOfIso_pair k (leftFactor k C D) (rightFactor k C D)
    (fun i => FusionImage.simple k (leftFactor k C D) (leftFullyFaithful k C D) i.rep)
    (fun j => FusionImage.simple k (rightFactor k C D) (rightFullyFaithful k C D) j.rep)
    (pairClasses k C D) (pairClassesRepIso k C D) s t w

end CatLib.Frobenius
