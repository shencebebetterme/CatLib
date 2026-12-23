/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 10:09:22 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.ReverseTensor
public import CatLib.TensorCategory.Factorization.ForwardExistence
public import CatLib.TensorCategory.RelativeSequence.Ordinary.Factorization
public import CatLib.TensorCategory.RelativeSequence.MoritaDual
public import CatLib.TensorCategory.Center.FiniteMoritaCriterion

/-! # A Morita partner of an extension with prescribed Morita representatives -/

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
universe l u v w a₀
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
open ExteriorRight
variable {k : Type v} [Field k] {A : Type a₀} {M : Type u} {C : Type (v+1)} {N : Type (v+1)}
    [Category.{v} A] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M]
    {T : DeligneTensorProduct.{v,v+1} k C M N}


variable [LinearModuleCategory A M k] [IsAlgClosed k]
    {Q : Type*} [Category.{v} Q] [FiniteTensorCategory k Q]
    (a : DualModel k A M Q) (X : Extension A T)
open FiniteFactorization
attribute [local instance] FiniteTensorCategory.reverseTensor
local notation "opC" => TensorExactSequence.Ordinary.rightModel k C

/-- Reversing the two composition products gives simultaneous Morita
witnesses for the kernel and the middle category. The other factor of
the new diagram is the original quotient category. -/
theorem IsForward.partners (ta : TransitiveAction A M) (Z : Diagram k Cᴹᵒᵖ Q)
    (h : IsForward a (opC) X Z) :
    AreCategoricallyMoritaEquivalent.{u,v} k A Qᴹᵒᵖ ∧
    AreCategoricallyMoritaEquivalent.{v+1,v} k X.middle Z.swapTensor.middle := by
  let := rightAction T
  let := additive T
  let := ExteriorRight.linear T
  let := X.linear
  let := RestrictAction.action X.quotient N
  let := RestrictAction.linear_of_endofunctors X.quotient
  obtain ⟨b,_⟩ := h
  exact ⟨⟨M,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      ModuleWeight.exact k ta,⟨a.witness⟩⟩,
    ⟨N,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      ModuleWeight.exact k (X.transitive ta),⟨b.witness⟩⟩⟩

/-- Basak–Gelaki 6.1, in any fixed Morita class. When the reference
category is Coh(G,ω), the second factor is group scheme theoretical
for the same G and ω. The first factor is C itself. -/
theorem factor_partner (ta : TransitiveAction A M) (nz : ∃ m : M, ¬ IsZero m)
    {G : Type w} [Category.{v} G] [FiniteTensorCategory k G]
    (g : AreCategoricallyMoritaEquivalent.{l,v} k G A) :
    ∃ (D : Type (max a₀ u v)) (_ : Category.{v} D) (_ : FiniteTensorCategory k D)
      (Y : Diagram k D C),
      AreCategoricallyMoritaEquivalent.{max w v,v} k G D ∧
      AreCategoricallyMoritaEquivalent.{v+1,v} k X.middle Y.middle := by
  obtain ⟨D,_,_,d,_⟩ := DualModel.exists_evaluation
    (ModuleWeight.exact k ta) (ta.indecomposable k) nz
  obtain ⟨Z,h⟩ := exists_forward d (opC) X ta nz
  obtain ⟨p,q⟩ := IsForward.partners d X ta Z h
  obtain ⟨e⟩ := g.equivalentCentersOfFiniteTensor.nonempty_linearBraidedEquivalence
  obtain ⟨f⟩ := p.equivalentCentersOfFiniteTensor.nonempty_linearBraidedEquivalence
  exact ⟨Dᴹᵒᵖ,inferInstance,inferInstance,Z.swapTensor,(e.trans f).symm.moritaOfFiniteCenters,q⟩

/-- The more precise version of 6.1. With the kernel module written as
N(L,ψ), the second factor is the dual at the very same (L,ψ). -/
theorem marked_partner (ta : TransitiveAction A M) (nz : ∃ m : M, ¬ IsZero m)
    {G R S : Type*} [Category.{v} G] [Category.{v} R] [Category.{v} S]
    [FiniteTensorCategory k G] [Abelian R] [Linear k R] [FiniteAbelianCategory k R]
    [MonoidalLeftAction G R] [LinearModuleCategory G R k]
    [Abelian S] [Linear k S] [FiniteAbelianCategory k S]
    [MonoidalLeftAction G S] [LinearModuleCategory G S k]
    (g : MoritaDualEquivalence (C := G) (D := A) k R)
    (ex : IsExactModuleAction G R) (n : ∃ x : R, ¬ IsZero x)
    (es : IsExactModuleAction G S) (p : DualModel.Sends (M := S) (L := M) g) :
    ∃ (D : Type (max a₀ u v)) (_ : Category.{v} D) (_ : FiniteTensorCategory k D)
      (Y : Diagram k D C),
      Nonempty (MoritaDualEquivalence (C := G) (D := D) k S) ∧
      AreCategoricallyMoritaEquivalent.{v+1,v} k X.middle Y.middle := by
  obtain ⟨D,_,_,d,_⟩ := DualModel.exists_evaluation
    (ModuleWeight.exact k ta) (ta.indecomposable k) nz
  obtain ⟨Z,h⟩ := exists_forward d (opC) X ta nz
  exact ⟨Dᴹᵒᵖ,inferInstance,inferInstance,Z.swapTensor,
    ⟨DualModel.common_witness g ex n es p d.witness⟩,(IsForward.partners d X ta Z h).2⟩

end CatLib.RelativeSequence.Extension
