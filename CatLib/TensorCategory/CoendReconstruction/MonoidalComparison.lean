/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:48:28 +08:00
-/
module

public import CatLib.TensorCategory.CoendReconstruction.ComparisonMaps
public import CatLib.HopfAlgebra.CoendReconstruction
public import CatLib.HopfAlgebra.ComoduleTensor.Lift
public import CatLib.TensorCategory.Reconstruction.FiberEquivalence

/-! # Monoidal reconstruction by finite comodules (EGNO 5.4.1)

The comparison of §1.10 lifts the two structural isomorphisms of the fiber
functor. Its coherence can be tested after forgetting the coaction, where
it reduces to the coherence of the original functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal

universe u

section Comparison
variable {k : Type u} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{u} k) [F.Monoidal] [HasCoend (bifunctor F)]
    [∀ X, FiniteDimensional k (F.obj X)]

/-- The coend comparison is strong monoidal before imposing exactness or
faithfulness on the functor. -/
instance comparison_monoidal : (comparison F).Monoidal :=
  monoidalOfFiberIso F (comparison F) (FiniteRightComodule.forget k (Coend F))
    (comparisonFiberIso F) (comparisonUnitIso F) (comparisonTensorIso F)
    (comparisonUnitIso_forget F) (comparisonTensorIso_forget F)

theorem comparison_ε : ε (comparison F) = (comparisonUnitIso F).hom := rfl

theorem comparison_μ (X Y : C) : μ (comparison F) X Y = (comparisonTensorIso F X Y).hom := rfl

/-- The comparison identifies the original tensor functor with the underlying
vector-space functor on its image. -/
instance comparisonFiberIso_isMonoidal : (comparisonFiberIso F).hom.IsMonoidal :=
  isMonoidal_monoidalOfFiberIso F (comparison F) (FiniteRightComodule.forget k (Coend F))
    (comparisonFiberIso F) (comparisonUnitIso F) (comparisonTensorIso F)
    (comparisonUnitIso_forget F) (comparisonTensorIso_forget F)

end Comparison

variable (k : Type u) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] (F : C ⥤ ModuleCat.{u} k) [F.Monoidal]

/-- EGNO 5.4.1, the forward reconstruction. The equivalence of EGNO 1.10.1 is
linear and strong monoidal, with a monoidal identification of fiber functors. -/
theorem fiberEquivalent (h : IsFiberFunctor k F) [EssentiallySmall.{u} C] [HasCoend (bifunctor F)] :
    letI := h.finite
    FiberEquivalent k F (FiniteRightComodule.forget k (Coend F)) := by
  let := h.finite
  let := h.linear
  let := h.faithful
  let := h.preservesFiniteLimits
  let := h.preservesFiniteColimits
  let := F.additive_of_preserves_binary_products
  let := comparison_isEquivalence F
  exact ⟨(comparison F).asEquivalence, comparison_linear F, comparison_monoidal F,
    comparisonFiberIso F, comparisonFiberIso_isMonoidal F⟩

end CatLib.MatrixCoefficient
