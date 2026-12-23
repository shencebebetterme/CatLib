/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 10:11:20 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.ExtensionPartner
public import CatLib.FusionCategory.Deligne.ForwardClasses
public import CatLib.FusionCategory.ReverseTensor
public import CatLib.FusionCategory.Dimension.MoritaConsequences

/-! # Group-theoretical factors of a Morita partner of an extension -/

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
    (X : Extension A T) [IsFusionCategory k X.middle]
open FiniteFactorization ClosedSimpleClasses
attribute [local instance] FiniteTensorCategory.reverseTensor

omit [IsAlgClosed k] [CharZero k] in
private theorem reverse_fusion (k : Type v) [Field k] (D : Type (v+1)) [Category.{v} D]
    [FiniteTensorCategory k D] [f : IsFusionCategory k D] : IsFusionCategory k Dᴹᵒᵖ := by
  let e := unmopEquiv D
  let : e.functor.Additive := inferInstanceAs (unmopFunctor D).Additive
  let : e.functor.Linear k := inferInstanceAs ((unmopFunctor D).Linear k)
  exact { semisimple := isFiniteSemisimple_of_equivalence e f.semisimple }

/-- Gelaki 4.2. The quotient need not itself be group-theoretical for
the kernel factor to be group-theoretical. Both embeddings in the
partner have the asserted exact factorization on their fusion images. -/
theorem group_theoretical_partner (ss : ∀ m : M, IsFiniteSemisimple m)
    (ind : IsIndecomposableModuleCategory k A M) (nz : ∃ m : M, ¬ IsZero m)
    (gt : IsGroupTheoreticalFusion k A) :
    ∃ (D : Type (v+1)) (_ : Category.{v} D) (_ : FusionCategory k D)
      (Y : Diagram k D C) (_ : IsFusionCategory k Y.middle),
      letI := FusionCategory.ofExisting k Y.middle
      Nonempty (MoritaDualEquivalence (C := A) (D := D) k M) ∧
      IsGroupTheoreticalFusion k D ∧
      AreCategoricallyMoritaEquivalent.{v+1,v} k X.middle Y.middle ∧
      ∀ [Fintype (SimpleClass Y.middle)],
        (FusionImage.classes k Y.first (Functor.FullyFaithful.ofFullyFaithful Y.first)).ExactFactorization
          (FusionImage.classes k Y.second (Functor.FullyFaithful.ofFullyFaithful Y.second)) := by
  have ex : IsExactModuleAction A M := fun _ _ _ => projective_of_semisimple ss _
  have ta := ind.transitive k ex
  obtain ⟨D,_,_,d,_⟩ := DualModel.exists_evaluation
    (ModuleWeight.exact k ta) (ta.indecomposable k) nz
  let c := TensorExactSequence.Ordinary.rightModel k C
  obtain ⟨Z,h⟩ := exists_forward d c X ta nz
  obtain ⟨p,q⟩ := IsForward.partners d X ta Z h
  obtain ⟨df,_,zf,_⟩ := IsForward.fusion d c X ta Z h
  let := reverse_fusion k D
  let := FusionCategory.ofExisting k Dᴹᵒᵖ
  refine ⟨Dᴹᵒᵖ,inferInstance,inferInstance,Z.swapTensor,reverse_fusion k Z.middle,⟨d.witness⟩,?_,q,?_⟩
  · obtain ⟨P,pointed,r⟩ := gt
    obtain ⟨e⟩ := r.nonempty_linearBraidedEquivalence
    exact ⟨P,pointed,(p.symm.trans e.symm.moritaOfCenters).equivalentCenters⟩
  · let := reverse_fusion k Z.middle
    let : IsFusionCategory k Z.swapTensor.middle := reverse_fusion k Z.middle
    let := FusionCategory.ofExisting k Z.swapTensor.middle
    intro _
    exact Z.swapTensor.exact.fusion_images

end CatLib.RelativeSequence.Extension
