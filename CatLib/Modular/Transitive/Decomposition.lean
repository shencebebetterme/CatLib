/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:41:35 +08:00
-/
module

public import CatLib.FusionCategory.Transitive.Factorization
public import CatLib.Modular.Transitive.Action
public import CatLib.Modular.MugerCriterion
public import CatLib.FusionCategory.ClosedSimpleRibbon

/-! # Transitive subcategories and uniqueness of the internal prime decomposition -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "Sub" => ClosedSimpleClasses ℂ C
local notation "V" => ClosedSimpleClasses.trivial (C := C) ℂ

variable {r : RibbonStructure C}

theorem action_iff : Action r ↔ Independent C := by
  refine ⟨Action.independent,fun h => h.action ?_⟩
  exact r.isModular_iff_isMugerNondegenerate.mpr h.ambient

namespace Action
variable (h : Action r)
include h

theorem subcategory (A : Sub) [Fintype (SimpleClass A.Category)] :
    Action (A.restrictRibbon r) := by
  let := BraidedFusionCategory.ofExisting ℂ A.Category
  exact action_iff.mpr (h.independent.subcategory A)

theorem no_weak (A : Sub) (int : ∃ z : ℤ, A.fpDim = z) : A = V :=
  h.independent.weak_subcategory A int

/-- Such a factorization is canonical inside the given category.
In particular it is independent of the order of extraction of the factors. -/
theorem factorization (A : Sub) : ∃! s : Set (Sub), Factorization A s :=
  h.independent.unique A

theorem canonical :
    Factorization (⊤ : Sub) {A | Prime A} := by
  have gen := h.independent.generated (⊤ : Sub)
  let : Finite (Sub) := finite_classes
  refine ⟨Set.toFinite _,fun _ a => a,?_,by simpa using gen⟩
  intro A a B b ne
  exact h.independent.separates b A fun le => ne ((a.2 B le).resolve_left b.1).symm

/-- Each successive splitting into a subcategory and its centralizer is
a bijection on labels, realized by tensor multiplication. -/
def splitLabels (h : Action r) (A : Sub) :
    SimpleClass A.Category × SimpleClass A.centralizer.Category ≃ SimpleClass C :=
  A.multiplicationEquiv (h.independent.nondegenerate A)

theorem product (A : Sub) :
    A.fpDim * A.centralizer.fpDim = fusionGlobalFPDim (C := C) ℂ :=
  A.fpDim_mul_centralizer_of_nondegenerate (h.independent.nondegenerate A)

end Action

section
variable {E : Type 1} [Category.{0} E] [BraidedFusionCategory ℂ E]
    [Fintype (SimpleClass E)] {rE : RibbonStructure E}
    (h : Action rE) (A : ClosedSimpleClasses ℂ E)
    {Q : Type 1} [Category.{0} Q] [Abelian Q] [Linear ℂ Q]
    (T : DeligneTensorProduct.{0,1} ℂ A.Category A.centralizer.Category Q)

include h in
theorem multiplication_equivalence :
    (T.lift A.multiplicationBilinear).obj.IsEquivalence :=
  A.isEquivalence_multiplicationLift (h.independent.nondegenerate A) T
end

end CatLib.Transitive
