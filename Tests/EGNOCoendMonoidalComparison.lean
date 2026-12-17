/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:48:59 +08:00
-/
import CatLib.TensorCategory.CoendReconstruction.MonoidalComparison

open CategoryTheory Limits CatLib CatLib.MatrixCoefficient

universe u
variable (k : Type u) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] (F : C ⥤ ModuleCat.{u} k) [F.Monoidal]

example (h : IsFiberFunctor k F) [EssentiallySmall.{u} C] :
    ∃ _ : HasCoend (bifunctor F), letI := h.finite
      FiberEquivalent k F (FiniteRightComodule.forget k (Coend F)) := by
  let := h.finite
  let := h.linear
  let := h.faithful
  let := h.preservesFiniteLimits
  let := h.preservesFiniteColimits
  let := F.additive_of_preserves_binary_products
  let := hasCoend F
  exact ⟨this, fiberEquivalent k F h⟩

#check comparison_monoidal
#check comparisonFiberIso_isMonoidal
#check fiberEquivalent
#print axioms coact_of_basis
#print axioms coact_tensor
#print axioms coact_unit
#print axioms comparisonTensorIso
#print axioms comparisonUnitIso
#print axioms comparison_monoidal
#print axioms comparisonFiberIso_isMonoidal
#print axioms fiberEquivalent
