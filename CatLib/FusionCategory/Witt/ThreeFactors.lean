/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 15:54:39 +08:00
-/
module

public import CatLib.FusionCategory.BraidedEmbedding
public import CatLib.FusionCategory.Dimension.MugerDecomposition
public import CatLib.FusionCategory.Deligne.CenterCriterion
public import CatLib.FusionCategory.Witt.Uniqueness

/-! # Splitting three mutually centralizing embeddings

For a nondegenerate full braided image its centralizer is a complementary
factor. Factoring a second time computes the sum of three Witt classes
without choosing an associator between iterated Deligne products.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X Y Z T : Model k}

/-- The complementary Witt model uses the full subcategory of the original
ambient category and its inherited braiding. -/
abbrev complementModel (X T : Model k) [Fintype (SimpleClass T.C)]
    (a : LinearBraidedEmbedding k X.C T.C) : Model k := by
  let S := (FusionImage.classes k a.F a.ff).centralizer
  let := BraidedFusionCategory.ofExisting k S.Category
  exact ofCategory k S.Category (FusionImage.nondegenerate_complement k
    a.F a.ff S.property.ι S.property.fullyFaithfulι X.nd T.nd a.centralizer_ι_essImage)

def complementProduct (X T : Model k) [Fintype (SimpleClass T.C)]
    (a : LinearBraidedEmbedding k X.C T.C) : Product X (complementModel X T a) T := by
  let S := (FusionImage.classes k a.F a.ff).centralizer
  let := BraidedFusionCategory.ofExisting k S.Category
  exact {
    F := a.F, G := S.property.ι, ff := a.ff, gg := S.property.fullyFaithfulι
    centralizer := a.centralizer_ι_essImage }

/-- If the three pairwise centralizing images account for the full dimension,
their Witt classes add to the ambient class. -/
theorem add_three_of_centralizes
    (a : LinearBraidedEmbedding k X.C T.C) (b : LinearBraidedEmbedding k Y.C T.C)
    (c : LinearBraidedEmbedding k Z.C T.C)
    (ab : ∀ x y, Centralizes (a.F.obj x) (b.F.obj y))
    (ac : ∀ x z, Centralizes (a.F.obj x) (c.F.obj z))
    (bc : ∀ y z, Centralizes (b.F.obj y) (c.F.obj z))
    (d : fusionGlobalFPDim (C := X.C) k * fusionGlobalFPDim (C := Y.C) k *
      fusionGlobalFPDim (C := Z.C) k = fusionGlobalFPDim (C := T.C) k) :
    classOf X + classOf Y + classOf Z = classOf T := by
  let := SimpleClass.fintype k T.C
  let U := complementModel X T a
  let := U.fusion
  let S := (FusionImage.classes k a.F a.ff).centralizer
  let p := complementProduct X T a
  let j : LinearBraidedEmbedding k Y.C U.C :=
    b.restrict S.property (fun y => (a.centralizer_mem _).mpr fun x => ab x y)
  let l : LinearBraidedEmbedding k Z.C U.C :=
    c.restrict S.property (fun z => (a.centralizer_mem _).mpr fun x => ac x z)
  have dim : fusionGlobalFPDim (C := Y.C) k * fusionGlobalFPDim (C := Z.C) k =
      fusionGlobalFPDim (C := U.C) k := by
    apply mul_left_cancel₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_fusionGlobalFPDim k X.C)))
    exact (mul_assoc _ _ _).symm.trans (d.trans p.globalFPDim.symm)
  let i : LinearBraidedEmbedding k U.C T.C := { F := S.property.ι, ff := S.property.fullyFaithfulι }
  let q : Product Y Z U :=
    { F := j.F, G := l.F, ff := j.ff, gg := l.ff
      centralizer := FusionImage.centralizer_of_globalFPDim k j.F j.ff l.F l.ff U.nd
        (fun y z => (i.centralizes _ _).mp (bc y z)) dim }
  rw [add_assoc, q.add]
  exact p.add

end CatLib.Witt
