/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:52:00 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.MarkedExtension
public import CatLib.FusionCategory.Deligne.FromFactorization

/-! # Reverse duality of fusion categories with a fixed kernel action -/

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
open RelativeSequence
attribute [local instance] inclusion fusionCategory
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [CategoryTheory.Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {S T : ClosedSimpleClasses k C}
    {L : Type (u+1)} [CategoryTheory.Category.{u} L] [Abelian L] [Linear k L]
    [FiniteAbelianCategory k L] [MonoidalLeftAction T.Category L] [LinearModuleCategory T.Category L k]

    {D Q : Type*} [CategoryTheory.Category.{u} D] [CategoryTheory.Category.{u} Q]
    [FusionCategory k D] [FusionCategory k Q]
    (a : DualModel k S.Category S.Category Q) (c : DualModel k T.Category L D)

include a in
/-- The reverse construction retains the full kernel module constraints.
Both endpoint models may be chosen before the middle category. -/
theorem marked_extension (h : S.ExactFactorization T)
    (ex : IsExactModuleAction T.Category L) (ind : IsIndecomposableModuleCategory k T.Category L)
    (nz : ∃ x : L, ¬ IsZero x) :
    letI := c.evalAction
    ∃ (W : Type (u+1)) (_ : CategoryTheory.Category.{u} W) (_ : Abelian W) (_ : Linear k W)
      (_ : FiniteAbelianCategory k W) (_ : MonoidalLeftAction C W) (_ : LinearModuleCategory C W k)
      (V : DeligneTensorProduct.{u,u+1} k L S.Category W)
      (E : Type (u+1)) (_ : CategoryTheory.Category.{u} E) (_ : FusionCategory k E)
      (b : DualModel k C W E)
      (U : Type (u+1)) (_ : CategoryTheory.Category.{u} U) (_ : Abelian U) (_ : Linear k U)
      (_ : FiniteAbelianCategory k U) (P : DeligneTensorProduct.{u,u+1} k Q L U)
      (_ : MonoidalLeftAction E U) (_ : LinearModuleCategory E U k)
      (j : D ⥤ E) (_ : j.Monoidal) (_ : j.Additive) (_ : IsTensorFunctor k j) (_ : j.Full),
      TransitiveAction C W ∧ RestrictionModel S.property.ι V P b.equiv ∧
      IsExactModuleAction D L ∧ IsIndecomposableModuleCategory k D L ∧
      Extends j P ∧ IsExact j P ∧ ExteriorRight.HasQuotient P j := by
  have e : FiniteFactorization.Exact (k := k) S.property.ι T.property.ι :=
    FiniteFactorization.exact_of_product h.product.swap (fun _ _ => ⟨Iso.refl _⟩)
  obtain ⟨W,_,_,_,_,_,_,V,E,_,_,b,U,_,_,_,_,P,act,lin,j,jm,ja,jt,jf,tw,_,r,t,d,x,y,q⟩ :=
    e.marked_extension a c nz ex ind
  let := b.fusion (ModuleWeight.exact k tw)
  let := FusionCategory.ofExisting k E
  exact ⟨W,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,V,
    E,inferInstance,inferInstance,b,U,inferInstance,inferInstance,inferInstance,inferInstance,
    P,act,lin,j,jm,ja,jt,jf,tw,r,t,d,x,y,q⟩

end CatLib.ClosedSimpleClasses.ExactFactorization
