/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:13:19 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.ReverseClasses
public import CatLib.FusionCategory.Deligne.ForwardClasses
public import CatLib.FusionCategory.Deligne.MarkedExtension

/-! # Gelaki's reverse extension in the marked presentation -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses.ExactFactorization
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
open scoped MonoidalRightAction
open Functor.LeftLinear Functor.LaxLeftLinear
open RelativeSequence.ExteriorRight
attribute [local instance] reverseAbelian
attribute [local instance] inclusion fusionCategory
set_option backward.isDefEq.respectTransparency false
open RelativeSequence FiniteFactorization
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [CategoryTheory.Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {S T : ClosedSimpleClasses k C}
    {L : Type*} [CategoryTheory.Category.{u} L] [Abelian L] [Linear k L]
    [FiniteAbelianCategory k L] [MonoidalLeftAction T.Category L] [LinearModuleCategory T.Category L k]

    {D Q : Type*} [CategoryTheory.Category.{u} D] [CategoryTheory.Category.{u} Q]
    [FusionCategory k D] [FusionCategory k Q]
    (a : DualModel k S.Category S.Category Q) (c : DualModel k T.Category L D)


/-- The marked diagram ordered as in ExFac(S,T). The input is a
factorization of the fusion subcategories themselves. -/
abbrev diagram (h : S.ExactFactorization T) : Diagram k S.Category T.Category where
  middle := C
  first := T.property.ι
  second := S.property.ι
  exact := (show Exact (k := k) S.property.ι T.property.ι from
    exact_of_product h.product.swap (fun _ _ => ⟨Iso.refl _⟩)).reverse

omit [CharZero k] in
/-- The regular case of Gelaki 4.1(ii) uses the given middle category
and the given inclusion of T. -/
theorem regular_sequence (h : S.ExactFactorization T) :
    ExteriorRight.HasQuotient h.diagram.exact.product T.property.ι :=
  h.diagram.exact.regular_quotient

variable {W : Type (u+1)} [CategoryTheory.Category.{u} W] [Abelian W]
    [Linear k W] [FiniteAbelianCategory k W] (P : DeligneTensorProduct.{u,u+1} k Q L W)

omit [FiniteAbelianCategory k L] in
/-- Gelaki 4.1(ii) for a semisimple indecomposable module. The middle
category of every realization of the reverse extension is fusion. -/
theorem reverse_is_fusion (h : S.ExactFactorization T)
    (Z : letI := c.evalAction; Extension D P)
    (r : h.diagram.IsReverse a P c Z) :
    letI := c.evalAction
    IsFusionCategory k Z.middle := by
  let := c.evalAction
  obtain ⟨x,b,_⟩ := r
  let := x.action
  let := x.linear
  exact b.fusion (ModuleWeight.exact k x.transitive)

include a in
/-- The extension has the prescribed class for every choice of the
Deligne product and every nonzero indecomposable semisimple module. -/
theorem reverse_classes (h : S.ExactFactorization T)
    (ss : ∀ m : L, IsFiniteSemisimple m)
    (ind : IsIndecomposableModuleCategory k T.Category L) (nz : ∃ m : L, ¬ IsZero m) :
    letI := c.evalAction
    let ex : IsExactModuleAction T.Category L := fun _ _ _ => projective_of_semisimple ss _
    ∃ Z : Extension D P, IsFusionCategory k Z.middle ∧ h.diagram.IsReverse a P c Z ∧
      betaM a P c ex ind nz (Quot.mk Diagram.Equivalent h.diagram) =
        Quot.mk Extension.Equivalent Z := by
  let := c.evalAction
  have ex : IsExactModuleAction T.Category L := fun _ _ _ => projective_of_semisimple ss _
  have ta := ind.transitive k ex
  obtain ⟨Z,r⟩ := h.diagram.exists_reverse a P c ta nz
  exact ⟨Z,reverse_is_fusion a c P h Z r,r,beta_eq h.diagram a P c ta nz r⟩

end CatLib.ClosedSimpleClasses.ExactFactorization
