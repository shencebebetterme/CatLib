/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:28:16 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.ForwardClasses
public import CatLib.FusionCategory.Deligne.FromTranslations

/-! # The marked forward map and its two fusion subcategories -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
open ClosedSimpleClasses

/-- From the finite tensor category formulation of factorization to the
two closed sets of simple isomorphism classes. -/
theorem Exact.fusion_images {k : Type v} [Field k] [IsAlgClosed k] {A B C : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [FusionCategory k A] [FusionCategory k B] [FusionCategory k C]
    [Fintype (SimpleClass B)]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j] [j.Full]
    (h : Exact (k := k) i j) :
    (FusionImage.classes k i (Functor.FullyFaithful.ofFullyFaithful i)).ExactFactorization
      (FusionImage.classes k j (Functor.FullyFaithful.ofFullyFaithful j)) := by
  refine ⟨?_,?_⟩
  · intro s
    obtain ⟨e,w⟩ := h.matching
    obtain ⟨p,rfl⟩ := e.surjective s
    let := IsTensorFunctor.simple_obj_of_full k i p.1.rep
    let := IsTensorFunctor.simple_obj_of_full k j p.2.rep
    let b := SimpleClass.repOfIso (i.obj p.1.rep)
    let c := SimpleClass.repOfIso (j.obj p.2.rep)
    let r := (w p).1.some ≪≫ tensorIso b.symm c.symm
    exact ⟨_,_,⟨_,⟨b.symm⟩⟩,⟨_,⟨c.symm⟩⟩,Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨r.hom,fun z => id_nonzero (e p).rep (by simpa [z] using r.hom_inv_id.symm)⟩⟩
  · intro s a b
    let := FusionCategory.simpleUnit (C := B) k
    exact s.of_rep.symm.trans (SimpleClass.of_eq_iff.mpr
      ((h.disjoint _ a b).simple (id_nonzero s.rep)))

end CatLib.FiniteFactorization
namespace CatLib.RelativeSequence.Extension
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
open ExteriorRight
variable {k : Type v} [Field k] {A C M : Type*} {N : Type (v+1)}
    [Category.{v} A] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FusionCategory k A] [FusionCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M]
    {T : DeligneTensorProduct.{v,v+1} k C M N}

variable [LinearModuleCategory A M k]
    {Q D : Type*} [Category.{v} Q] [Category.{v} D]
    [FiniteTensorCategory k Q] [FiniteTensorCategory k D]
    (a : DualModel k A M Q) (c : DualModel k C C D)
    (X : Extension A T)

open FiniteFactorization

variable [IsAlgClosed k] [CharZero k]

/-- Gelaki 4.1(i) with both marked embeddings. The finite tensor
factorization has the required fusion images. -/
theorem IsForward.fusion [IsFusionCategory k X.middle] (ta : TransitiveAction A M)
    (Z : Diagram k D Q) (h : IsForward a c X Z) :
    ∃ (_ : IsFusionCategory k Q) (_ : IsFusionCategory k D) (_ : IsFusionCategory k Z.middle),
      letI := FusionCategory.ofExisting k Q
      letI := FusionCategory.ofExisting k D
      letI := FusionCategory.ofExisting k Z.middle
      ∀ [Fintype (SimpleClass Z.middle)],
      (FusionImage.classes k Z.first (Functor.FullyFaithful.ofFullyFaithful Z.first)).ExactFactorization
        (FusionImage.classes k Z.second (Functor.FullyFaithful.ofFullyFaithful Z.second)) := by
  let := rightAction T
  let := additive T
  let := ExteriorRight.linear T
  let := X.linear
  let := RestrictAction.action X.quotient N
  let := RestrictAction.linear_of_endofunctors X.quotient
  obtain ⟨b,_⟩ := h
  let := FusionCategory.ofExisting k X.middle
  let af := a.fusion (ModuleWeight.exact k ta)
  let cf := c.fusion (ModuleWeight.exact k (FiniteFactorization.regular_transitive (D := C) k))
  let bf := b.fusion (ModuleWeight.exact k (X.transitive ta))
  refine ⟨af,cf,bf,?_⟩
  let := FusionCategory.ofExisting k Q
  let := FusionCategory.ofExisting k D
  let := FusionCategory.ofExisting k Z.middle
  intro _
  exact Z.exact.fusion_images

end CatLib.RelativeSequence.Extension
