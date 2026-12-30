/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SimpleComponentIso
public import CatLib.FusionCategory.Grothendieck.FusionDuality

public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Natural transformations on a split semisimple category -/

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CatLib
namespace CatLib.FusionCenter

section Semisimple

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [IsMultifusionCategory k C]
attribute [local instance] Abelian.hasFiniteBiproducts

include k in
/-- One may choose the summands of a semisimple decomposition among the fixed representatives. -/
theorem exists_rep_decomposition (X : C) :
    ∃ (n : ℕ) (v : Fin n → SimpleClass C), Nonempty (X ≅ ⨁ fun j => (v j).rep) := by
  exact (IsMultifusionCategory.semisimple (k := k) X).exists_rep_decomposition

include k in
/-- Morphisms out of X are determined by precomposition with maps from simple representatives. -/
theorem hom_ext_from_simple {X Y : C} {f g : X ⟶ Y}
    (h : ∀ (i : SimpleClass C) (a : i.rep ⟶ X), a ≫ f = a ≫ g) : f = g := by
  exact Semisimple.map_ext_simple (𝟭 C) (IsMultifusionCategory.semisimple (k := k) X) h

include k
variable [IsAlgClosed k] {F : C ⥤ C} [F.Additive] [F.Linear k]
variable (s : ∀ i : SimpleClass C, i.rep ≅ F.obj i.rep)

/-- A family of isomorphisms on the simple representatives extends to a natural isomorphism. -/
theorem exists_natIso_extending_simples :
    ∃ p : 𝟭 C ≅ F, ∀ i, p.hom.app i.rep = (s i).hom := by
  let ss := IsMultifusionCategory.semisimple (k := k) (C := C)
  let split := split_of_isAlgClosed C k
  exact ⟨Semisimple.isoOfSimpleComponents k split ss (𝟭 C) F s,
    Semisimple.isoOfSimpleComponents_hom_app k split ss (𝟭 C) F s⟩

/-- Extend a family on simple representatives to one object, testing its compatibility
against arbitrary maps out of each representative. -/
theorem exists_simple_extension_component (X : C) :
    ∃ p : X ≅ F.obj X, ∀ (i : SimpleClass C) (a : i.rep ⟶ X),
      a ≫ p.hom = (s i).hom ≫ F.map a := by
  obtain ⟨p, hp⟩ := exists_natIso_extending_simples k s
  refine ⟨p.app X, fun i a => ?_⟩
  exact (p.hom.naturality a).trans (by rw [hp])

end Semisimple

end CatLib.FusionCenter
