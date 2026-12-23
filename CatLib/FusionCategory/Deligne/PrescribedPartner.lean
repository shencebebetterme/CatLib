/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:14:07 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.GroupTheoreticalPartner
public import CatLib.TensorCategory.Factorization.Unreverse
public import CatLib.TensorCategory.RelativeSequence.MixedModel

/-! # Exact factorization in the two prescribed fusion categories -/

@[expose] public section
noncomputable section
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
variable {k : Type v} [Field k] {A C M : Type (v+1)} {N : Type (v+1)}
    [Category.{v} A] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FusionCategory k A] [FusionCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M]
    {T : DeligneTensorProduct.{v,v+1} k C M N}


variable [LinearModuleCategory A M k] [IsAlgClosed k] [CharZero k]
    {Q : Type (v+1)} [Category.{v} Q] [FusionCategory k Q]
open FiniteFactorization ClosedSimpleClasses
attribute [local instance] FiniteTensorCategory.reverseTensor

/-- The first factor is given in bimodule order. The monoidal comparisons
are retained on the composition-order dual before reversing. -/
def Prescribed (v₀ : MoritaDualEquivalence (C:=A) (D:=Q) k M) (X : Extension A T) : Prop :=
  ∃ Y : Diagram k Cᴹᵒᵖ Qᴹᵒᵖ,
    IsForward (DualModel.ofWitness v₀) (TensorExactSequence.Ordinary.rightModel k C) X Y ∧
    AreCategoricallyMoritaEquivalent.{v+1,v} k X.middle Y.unreverse.middle ∧
    ∃ _ : IsFusionCategory k Y.unreverse.middle,
      letI := FusionCategory.ofExisting k Y.unreverse.middle
      ∀ [Fintype (SimpleClass Y.unreverse.middle)],
        (FusionImage.classes k Y.unreverse.first
          (Functor.FullyFaithful.ofFullyFaithful Y.unreverse.first)).ExactFactorization
        (FusionImage.classes k Y.unreverse.second
          (Functor.FullyFaithful.ofFullyFaithful Y.unreverse.second))

theorem prescribed_partner (v₀ : MoritaDualEquivalence (C:=A) (D:=Q) k M)
    (X : Extension A T) [IsFusionCategory k X.middle] (ta : TransitiveAction A M)
    (nz : ∃ m : M, ¬ IsZero m) : Prescribed v₀ X := by
  let d := DualModel.ofWitness v₀
  let c := TensorExactSequence.Ordinary.rightModel k C
  obtain ⟨Y,h⟩ := exists_forward d c X ta nz
  obtain ⟨_,_,yf,_⟩ := IsForward.fusion d c X ta Y h
  let e := unmopEquiv Y.middle
  let : e.functor.Additive := inferInstanceAs (unmopFunctor Y.middle).Additive
  let : e.functor.Linear k := inferInstanceAs ((unmopFunctor Y.middle).Linear k)
  let : IsFusionCategory k Y.middleᴹᵒᵖ :=
    { semisimple := isFiniteSemisimple_of_equivalence e yf.semisimple }
  let : IsFusionCategory k Y.unreverse.middle := inferInstanceAs (IsFusionCategory k Y.middleᴹᵒᵖ)
  refine ⟨Y,h,(IsForward.partners d X ta Y h).2,inferInstance,?_⟩
  let := FusionCategory.ofExisting k Y.unreverse.middle
  intro _
  exact Y.unreverse.exact.fusion_images

end CatLib.RelativeSequence.Extension
