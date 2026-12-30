/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:15:48 +08:00
-/
module

public import CatLib.FusionCategory.ClosedSimpleClasses
public import CatLib.FusionCategory.EtaleImage
public import CatLib.TensorCategory.Module.SeparableSubcategory

/-! # Connected étale algebras supported on a full fusion subcategory

When all connected étale algebras are supported on a given set of
simple classes, inclusion gives an order isomorphism on the actual
algebra classes. No quotient by braided autoequivalences is taken.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory CondensableAlgebraClass
open scoped CategoryTheory.Obj
attribute [local instance] fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    (S : ClosedSimpleClasses k C)

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
/-- Étaleness restricts to any full fusion subcategory containing the carrier. -/
theorem restrictEtaleAlgebra {A : C} [MonObj A] (a : IsEtaleAlgebraObject A)
    (h : S.property A) :
    letI := restrictMonObj S.property h
    IsEtaleAlgebraObject (⟨A,h⟩ : S.Category) := by
  let := restrictMonObj S.property h
  refine ⟨⟨?_⟩,a.2.restrict S.property h⟩
  apply ObjectProperty.hom_ext
  exact a.1.mul_comm

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
theorem restrictEtale {A : C} [MonObj A] (a : IsConnectedEtaleAlgebraObject k A)
    (h : S.property A) :
    letI := restrictMonObj S.property h
    IsConnectedEtaleAlgebraObject k (⟨A,h⟩ : S.Category) := by
  let := restrictMonObj S.property h
  exact ⟨S.restrictEtaleAlgebra a.1 h, (tensorUnitHomEquiv (k := k) S.property.ι
    S.property.fullyFaithfulι (⟨A,h⟩ : S.Category)).finrank_eq.trans a.2⟩

variable (h : ∀ (A : C) [MonObj A], IsConnectedEtaleAlgebraObject k A → S.property A)

/-- Inclusion preserves and reflects the embedding order and reaches
every class whose carrier lies in the subcategory. -/
def condensableOrderIso :
    CondensableAlgebraClass k S.Category ≃o CondensableAlgebraClass k C :=
  orderIsoOfEssImage S.property.ι S.property.fullyFaithfulι
    (fun A _ a => ⟨⟨A, h A a⟩, ⟨Iso.refl A⟩⟩)

@[simp] theorem condensableOrderIso_of {A : S.Category} [MonObj A]
    (a : IsConnectedEtaleAlgebraObject k A) :
    S.condensableOrderIso h (of a) = of (a.map S.property.ι S.property.fullyFaithfulι) := rfl

@[simp] theorem fpDim_condensableOrderIso (x : CondensableAlgebraClass k S.Category) :
    fpDim (S.condensableOrderIso h x) = fpDim x :=
  fpDim_mapEmbedding S.property.ι S.property.fullyFaithfulι x

end CatLib.ClosedSimpleClasses
