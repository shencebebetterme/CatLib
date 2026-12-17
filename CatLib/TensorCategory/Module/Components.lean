/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:31:47 +08:00
-/
module

public import CatLib.TensorCategory.Module.OrbitSplitting
public import CatLib.CategoryTheory.Abelian.IndecomposableDecomposition

/-! # Components of an exact module category (EGNO 7.6.7–8)

There may be infinitely many orbits. The internal direct sum condition
therefore asks for a finite biproduct for each individual object. Distinct
components have zero Hom spaces, so all morphisms are block diagonal.
-/

@[expose] public section
namespace CatLib

open CategoryTheory Limits MonoidalCategory
open scoped CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {M : Type*} [Category* M] [Abelian M]

/-- Internal direct sum of full module subcategories. Repeated terms from one
component may be combined by closure under finite biproducts. -/
structure IsInternalModuleDirectSum (C : Type*) [Category* C] [MonoidalCategory C]
    [MonoidalLeftAction C M] {ι : Type*} (S : ι → ObjectProperty M) : Prop where
  serre (i : ι) : (S i).IsSerreClass
  stable (i : ι) : IsModuleSubcategory C (S i)
  orthogonal {i j : ι} (ne : i ≠ j) {X Y : M} (x : S i X) (y : S j Y) (f : X ⟶ Y) : f = 0
  decompose (X : M) : ∃ (n : ℕ) (V : Fin n → M), (∀ a, ∃ i, S i (V a)) ∧ Nonempty (X ≅ ⨁ V)

variable (k : Type*) [Field k] [Linear k M]
    {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    [MonoidalLeftAction C M] [Abelian C] [Linear k C] [EnoughProjectives C]
    [LinearModuleCategory C M k] (h : IsExactModuleAction C M)

/-- The set of orbits of the action on simple classes. -/
abbrev ActionOrbit := Quotient (actionOrbitSetoid k h)

/-- All simple factors must lie in the specified orbit. -/
def actionComponent (o : ActionOrbit k h) : ObjectProperty M :=
  simpleSupportIn {i | Quotient.mk (actionOrbitSetoid k h) i = o}

namespace actionComponent
variable (o : ActionOrbit k h)

instance : (actionComponent k h o).IsSerreClass := simpleSupportIn_isSerreClass _

/-- Transitivity keeps the translate in the same orbit. -/
theorem stableSet : IsActionStableSet C {i | Quotient.mk (actionOrbitSetoid k h) i = o} :=
  fun _ _ hi ij => (Quotient.sound (s := actionOrbitSetoid k h) ij).symm.trans hi

theorem stable : IsModuleSubcategory C (actionComponent k h o) :=
  (stableSet k h o).isModuleSubcategory k

theorem linearModuleCategory :
    letI := fullSubcategoryAction (actionComponent k h o) (stable k h o)
    LinearModuleCategory C (actionComponent k h o).FullSubcategory k :=
  (stableSet k h o).linearModuleCategory k

/-- Every component inherits exactness. -/
theorem exact :
    letI := fullSubcategoryAction (actionComponent k h o) (stable k h o)
    IsExactModuleAction C (actionComponent k h o).FullSubcategory :=
  (stableSet k h o).isExactModuleAction k h

/-- The orbit of any simple quotient of an indecomposable contains all its factors. -/
theorem of_indecomposable {X : M} (hx : Indecomposable X) :
    ∃ i, actionComponent k h i X := by
  obtain ⟨i, p, ep⟩ := (LocallyFinite.finite_length (k := k) X).exists_epi_simple hx.1
  let q := Quotient.mk (actionOrbitSetoid k h) i
  refine ⟨q, ?_⟩
  rcases (stableSet k h q).support_of_indecomposable k h hx with a | b
  · exact a
  · exact (b i ⟨_, 𝟙 _, p, inferInstance, ep⟩ rfl).elim

/-- EGNO (7.9). The full subcategories form an internal direct sum, without
any finiteness assumption on the set of simple objects of M. -/
theorem directSum : IsInternalModuleDirectSum C (actionComponent k h) where
  serre _ := inferInstance
  stable := stable k h
  orthogonal {i j} ne {_ _} x y f := by
    apply hom_eq_zero_of_disjoint_classes _ x y f
    apply simpleSupportIn_disjoint k
    exact Set.disjoint_left.mpr fun _ a b => ne (Eq.trans (Eq.symm a) b)
  decompose X := by
    obtain ⟨n, V, hv, e⟩ :=
      (LocallyFinite.finite_length (k := k) X).exists_indecomposable_decomposition
    exact ⟨n, V, fun a => of_indecomposable k h (hv a), e⟩

end actionComponent
end CatLib
