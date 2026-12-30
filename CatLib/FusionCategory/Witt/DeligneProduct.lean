/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:05:41 +08:00
-/
module

public import CatLib.FusionCategory.Witt.Presentation
public import CatLib.CategoryTheory.Abelian.DeligneProduct.Variables
public import CatLib.FusionCategory.Deligne.CenterCriterion
public import CatLib.TensorCategory.Deligne.FPDimension
public import CatLib.FusionCategory.Witt.FullyFaithful
public import CatLib.TensorCategory.Presentable.CentralFunctor

/-! # Addition in the Witt group from a braided Deligne product

The two embeddings obtained by fixing a tensor unit centralize one
another. The product dimension formula makes their images complementary.
This gives the product relation for any choice of Deligne realization.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y Z : Model k}

universe v a b c

/-- The canonical embeddings can be computed on any braided models of
the three categories. In particular, the object universes of the supplied
Deligne product need not agree with those of the Witt generators. -/
def Product.ofDeligneModels
    {C : NondegenerateBraidedFusion.{a,v} k} {D : NondegenerateBraidedFusion.{b,v} k}
    {P : NondegenerateBraidedFusion.{c,v} k}
    (i : LinearBraidedEquivalence k X.C C.C) (j : LinearBraidedEquivalence k Y.C D.C)
    (e : LinearBraidedEquivalence k P.C Z.C)
    (T : C.C × D.C ⥤ P.C) [T.Monoidal]
    (h : IsDeligneProduct k T) (hb : IsProdBraided T) : Product X Y Z := by
  let := AdmitsFusion.ofExisting k C.C
  let := AdmitsFusion.ofExisting k D.C
  let := AdmitsFusion.ofExisting k P.C
  have : Fact (IsProdBraided T) := ⟨hb⟩
  have := h.additive_fstFunctor
  have := h.linear_fstFunctor
  have := h.additive_sndFunctor
  have := h.linear_sndFunctor
  have := AdmitsTensor.simple_unit k P.C
  have nz := id_nonzero (𝟙_ P.C)
  have sc := (AdmitsTensor.unit_scalars (k := k) (C := P.C)).2
  have := faithful_of_monoidal k (fstFunctor T) nz
  have := faithful_of_monoidal k (sndFunctor T) nz
  have := full_of_hasTrivialMugerCenter k (fstFunctor T)
    (hasTrivialMugerCenter_iff_isMugerNondegenerate.mpr C.nd) sc
  have := full_of_hasTrivialMugerCenter k (sndFunctor T)
    (hasTrivialMugerCenter_iff_isMugerNondegenerate.mpr D.nd) sc
  let F := i.equiv.functor ⋙ fstFunctor T ⋙ e.equiv.functor
  let G := j.equiv.functor ⋙ sndFunctor T ⋙ e.equiv.functor
  let ff := Functor.FullyFaithful.ofFullyFaithful F
  let gg := Functor.FullyFaithful.ofFullyFaithful G
  refine { F := F, G := G, ff := ff, gg := gg, centralizer :=
    FusionImage.centralizer_of_globalFPDim k F ff G gg Z.nd ?_ ?_ }
  · intro U V
    exact (centralizes_map_iff e.equiv.functor _ _).mpr
      (PrTensorLemmas.centralize_sectL_sectR hb (i.equiv.functor.obj U) (j.equiv.functor.obj V))
  · rw [fusionGlobalFPDim_equivalence k i.equiv, fusionGlobalFPDim_equivalence k j.equiv,
      ← fusionGlobalFPDim_equivalence k e.equiv]
    exact h.FPdimCat_eq_mul.symm

/-- The canonical factor embeddings of a braided Deligne product give
a Witt product witness. -/
def Product.ofDeligne (T : X.C × Y.C ⥤ Z.C) [T.Monoidal]
    (h : IsDeligneProduct k T) (hb : IsProdBraided T) : Product X Y Z :=
  Product.ofDeligneModels (C := X) (D := Y) (P := Z) .refl .refl .refl T h hb

end CatLib.Witt
