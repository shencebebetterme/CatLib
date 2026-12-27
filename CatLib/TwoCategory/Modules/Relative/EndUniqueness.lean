/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:38:46 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.EndUniversal
public import CatLib.TwoCategory.Modules.Relative.EndOuterMonoidal
public import CatLib.TensorCategory.Module.RelativeUniqueness

/-! # The relative product of the two central endomorphism categories

The canonical relative product admits its monoidal structure and the
comparison of the two outer center actions. Any other realization is
linearly and monoidally equivalent to this one, respecting those actions.
No rigidity is needed for the category of endomorphisms.

See Kong–Zheng, *The center functor is fully faithful*, §3,
and quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Prod
attribute [local instance] DualModuleCategory.abelian RelativeCenter.imageLeftDual
  RelativeCenter.imageRightDual finiteEnd endLeftAction endRightAction
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5000
universe v

variable {k : Type*} [Field k] [IsAlgClosed k] {C D E : Type v}
    [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]
    {M : FiniteBimoduleCategory.{v,v} k C D} {N : FiniteBimoduleCategory.{v,v} k D E}
    {P : FiniteBimoduleCategory.{v,v} k C E}
    (T : BimoduleTensorProduct.{v,v} k C D E M.carrier N.carrier P.carrier)
    (hd : IsIndecomposableMultitensorCategory D)

local notation "W" => (M.centerLeft ⋙ Center.forget M.endCat).prod
  (N.centerRight ⋙ Center.forget N.endCat)

/-- The canonical strong monoidal structure on the balanced tensor. -/
instance endTensorProduct_monoidal : (endTensorProduct T hd).tensor.obj.toFunctor.Monoidal :=
  inferInstanceAs (endTensor T).Monoidal

theorem endTensorProduct_compatible :
    BalancedBifunctor.TensorCompatible M.centerRight N.centerLeft (endTensorProduct T hd).tensor.obj :=
  endBalanced_compatible T

/-- The comparison equivalence is monoidal and intertwines both outer
centers for every compatible realization of the relative product. -/
theorem endTensorProduct_unique
    {Q : Type v} [Category.{v} Q] [Abelian Q] [Linear k Q]
    [MonoidalCategory Q] [MonoidalPreadditive Q] [MonoidalLinear k Q]
    [∀ X : Q, PreservesFiniteColimits (tensorLeft X)]
    [∀ X : Q, PreservesFiniteColimits (tensorRight X)]
    (R : RelativeDeligneTensorProduct.{v,v} (C := Center D) (M := M.endCat) (N := N.endCat)
      (P := Q) k) [R.tensor.obj.toFunctor.Monoidal]
    (hR : BalancedBifunctor.TensorCompatible M.centerRight N.centerLeft R.tensor.obj)
    (A : Center C × Center E ⥤ Center Q) [A.Monoidal]
    (i : (W) ⋙ R.tensor.obj.toFunctor ≅ A ⋙ Center.forget Q) [i.hom.IsMonoidal]
    (cross : ∀ t : Center C × Center E, ∀ x : M.endCat × N.endCat,
      FusionCenter.Crosses R.tensor.obj.toFunctor
        (((M.centerLeft.obj t.1).2.β x.1).hom ×ₘ ((N.centerRight.obj t.2).2.β x.2).hom)
        (A.obj t) (i.hom.app t)) :
    ∃ _ : (R.comparison (endTensorProduct T hd)).functor.Monoidal,
      MonoidallyIsomorphic P.centerPair
        (A ⋙ FusionCenter.mapEquivalence (R.comparison (endTensorProduct T hd)).functor) := by
  let (X : P.endCat) : PreservesFiniteColimits (tensorLeft X) := (P.endTensor_rightExact X).1
  let (X : P.endCat) : PreservesFiniteColimits (tensorRight X) := (P.endTensor_rightExact X).2
  let σ (t : Center C × Center E) (x : M.endCat × N.endCat) :
      (W).obj t ⊗ x ⟶ x ⊗ (W).obj t :=
    ((M.centerLeft.obj t.1).2.β x.1).hom ×ₘ ((N.centerRight.obj t.2).2.β x.2).hom
  let b : (W) ⋙ (endTensorProduct T hd).tensor.obj.toFunctor ≅ P.centerPair ⋙ Center.forget _ :=
    outerComparison T
  let : b.hom.IsMonoidal := outerComparison_monoidal T
  exact RelativeDeligneTensorProduct.compare_over (k := k) (J := Center C × Center E)
    (P := Q) (Q := P.endCat) M.centerRight N.centerLeft R (endTensorProduct T hd)
    hR (endTensorProduct_compatible T hd) (W) σ A P.centerPair i b cross
    (fun t x => outerComparison_crossing T t x.1 x.2)

end CatLib.FiniteBimoduleCategory
