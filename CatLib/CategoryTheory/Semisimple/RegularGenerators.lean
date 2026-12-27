/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Finite semisimple categories, regular morphisms and linear functors given on simple objects.
-/
public import CatLib.CategoryTheory.Semisimple.FiniteSemisimpleOfFamily
public import CatLib.CategoryTheory.Semisimple.SimpleRepresentatives
public import CatLib.CategoryTheory.Semisimple.Abelian.Indecomposable
public import CatLib.TensorCategory.UnitScalar
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Preadditive.Mat
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map

@[expose] public section
/-! # Finite semisimple categories by their regular morphisms -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple CatLib.TensorCategory

universe w v u u₂

namespace CategoryTheory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

namespace Linear.IsFiniteSemisimple

variable {k}

/-- In a finite semisimple category every object is covered by simple objects. -/
theorem exists_cover (h : IsFiniteSemisimple k C) (X : C) :
    ∃ (n : ℕ) (S : Fin n → C) (ι : ∀ a, S a ⟶ X) (π : ∀ a, X ⟶ S a),
      (∀ a, Simple (S a)) ∧ ∑ a, π a ≫ ι a = 𝟙 X := by
  obtain ⟨n, S, π, ι, hS, -, hsum⟩ := (h.decompose X).exists_total
  exact ⟨n, S, ι, π, hS, hsum⟩

/-- Every morphism of a finite semisimple category has a generalised inverse. -/
theorem exists_regular (h : IsFiniteSemisimple k C) {X Y : C} (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f :=
  SemisimpleAbelian.exists_regular_of_schur (fun Z : C => Simple Z)
    (fun hS hT _ ht => h.isIso_of_ne_zero hS hT ht) (exists_cover h) f

/-- A nonzero object receives a nonzero map from a representative of a simple class. -/
theorem _root_.CatLib.SimpleClass.exists_hom_ne_zero [CatLib.HasSimpleBiproducts C]
    {X : C} (hX : 𝟙 X ≠ 0) :
    ∃ (j : CatLib.SimpleClass C) (f : j.rep ⟶ X), f ≠ 0 := by
  obtain ⟨S, hS, r, hr⟩ := CatLib.HasSimpleBiproducts.exists_simple_retract_comp_ne_zero hX
  obtain ⟨j, ⟨e⟩⟩ := CatLib.SimpleClass.exists_iso_rep S hS
  refine ⟨j, e.inv ≫ r.i, fun hf => hr ?_⟩
  rw [Category.comp_id, ← e.hom_inv_id_assoc r.i, hf, comp_zero]

/-- A compatible finite abelian structure follows from a finite Schur skeleton. -/
theorem admitsFiniteAbelian (h : IsFiniteSemisimple k C) : CatLib.AdmitsFiniteAbelian k C := by
  have := h.toIsSemisimpleCategory
  have := h.finite_simpleClasses
  exact SemisimpleAbelian.isFiniteAbelian_of_regular k h.exists_regular h.finiteDimensional_hom
    (fun j : CatLib.SimpleClass C => j.rep) fun _ => CatLib.SimpleClass.exists_hom_ne_zero

end Linear.IsFiniteSemisimple

/-- Regularity, finite-dimensional morphism spaces and a finite generating
family imply finite semisimplicity over an arbitrary field. -/
theorem isFiniteSemisimpleCategory_of_regular [HasFiniteBiproducts C]
    [IsIdempotentComplete C] (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) {J : Type*} [Finite J] (G : J → C)
    (hG : ∀ A : C, 𝟙 A ≠ 0 → ∃ (j : J) (f : G j ⟶ A), f ≠ 0) :
    Linear.IsFiniteSemisimple k C := by
  have := SemisimpleAbelian.isFiniteAbelian_of_regular k hreg hfin G hG
  have := SemisimpleAbelian.isSemisimple_of_regular k hreg fun X => hfin X X
  exact Linear.IsFiniteSemisimple.of_admits k C

end CategoryTheory
