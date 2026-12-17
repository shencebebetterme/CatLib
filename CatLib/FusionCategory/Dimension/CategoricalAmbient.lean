/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:53:15 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.CategoricalCentralizer

/-! # The ambient dimension in the categorical centralizer formula -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory
open scoped Classical
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- Simples of the whole subcategory are exactly the ambient simple classes. -/
def topLabelEquiv : (⊤ : ClosedSimpleClasses k C).Label ≃ SimpleClass C :=
  ⟨Subtype.val, fun i => ⟨i, True.intro⟩, fun _ => rfl, fun _ => rfl⟩

/-- On the top subcategory the sum gives the ambient categorical dimension
for any choice of the identifications of the simple objects with their double duals. -/
theorem categoricalDim_top (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    (⊤ : ClosedSimpleClasses k C).categoricalDim = categoricalDimOfIso k s := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  rw [categoricalDim_eq_sum _ s]
  unfold categoricalDimOfIso
  exact Fintype.sum_equiv (topLabelEquiv (k := k)) _ _ fun _ => rfl

/-- EGNO (8.81), expressed directly using the categorical dimension of the ambient category. -/
theorem categoricalDim_mul_centralizer_eq_ambient {D : Type*} [Category* D] [BraidedFusionCategory k D]
    (A : ClosedSimpleClasses k D) (s : ∀ i : SimpleClass D, i.rep ≅ (doubleDual D).obj i.rep) :
    A.categoricalDim * A.centralizer.categoricalDim =
      categoricalDimOfIso k s * (A ⊓ (⊤ : ClosedSimpleClasses k D).centralizer).categoricalDim := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := D)
  let := Fintype.ofFinite (SimpleClass D)
  rw [A.categoricalDim_mul_centralizer, categoricalDim_top s]

end CatLib.ClosedSimpleClasses
