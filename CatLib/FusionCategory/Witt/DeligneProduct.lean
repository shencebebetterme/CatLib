/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:05:41 +08:00
-/
module

public import CatLib.FusionCategory.Witt.Presentation
public import CatLib.CategoryTheory.Abelian.DeligneProduct.Variables
public import CatLib.FusionCategory.Deligne.CenterCriterion
public import CatLib.FusionCategory.Witt.DeligneFPdim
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

/-- The canonical factor embeddings of a braided Deligne product give
a Witt product witness. -/
def Product.ofDeligne (T : X.C × Y.C ⥤ Z.C) [T.Monoidal]
    (h : IsDeligneProduct k T) (hb : IsProdBraided T) : Product X Y Z := by
  let := AdmitsFusion.ofExisting k X.C
  let := AdmitsFusion.ofExisting k Y.C
  let := AdmitsFusion.ofExisting k Z.C
  have : Fact (IsProdBraided T) := ⟨hb⟩
  have := h.additive_fstFunctor
  have := h.linear_fstFunctor
  have := h.additive_sndFunctor
  have := h.linear_sndFunctor
  have := AdmitsTensor.simple_unit k Z.C
  have nz := id_nonzero (𝟙_ Z.C)
  have sc := (AdmitsTensor.unit_scalars (k := k) (C := Z.C)).2
  have := faithful_of_monoidal k (fstFunctor T) nz
  have := faithful_of_monoidal k (sndFunctor T) nz
  have := full_of_hasTrivialMugerCenter k (fstFunctor T)
    (hasTrivialMugerCenter_iff_isMugerNondegenerate.mpr X.nd) sc
  have := full_of_hasTrivialMugerCenter k (sndFunctor T)
    (hasTrivialMugerCenter_iff_isMugerNondegenerate.mpr Y.nd) sc
  let ff := Functor.FullyFaithful.ofFullyFaithful (fstFunctor T)
  let gg := Functor.FullyFaithful.ofFullyFaithful (sndFunctor T)
  exact {
    F := fstFunctor T
    G := sndFunctor T
    ff := ff
    gg := gg
    centralizer := FusionImage.centralizer_of_globalFPDim k _ ff _ gg Z.nd
      (PrTensorLemmas.centralize_sectL_sectR hb) h.FPdimCat_eq_mul.symm }

end CatLib.Witt
