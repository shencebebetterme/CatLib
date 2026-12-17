/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:45:43 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Finite

/-! # Simple quotients of finite semisimple objects

For `P ≅ ⨁ V` with simple summands, every epimorphism `p : P ⟶ X`
to a simple object restricts to an isomorphism on some summand.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped Classical
namespace CatLib
variable {C : Type*} [Category* C] [Abelian C]
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Any epimorphism from a finite sum of simples onto a simple object splits.
At least one component is nonzero, so Schur's lemma gives a section. -/
theorem IsFiniteSemisimple.isSplitEpi {P X : C} (hP : IsFiniteSemisimple P) [Simple X]
    (p : P ⟶ X) [Epi p] : IsSplitEpi p := by
  obtain ⟨n, V, hV, ⟨e⟩⟩ := hP
  let f := e.inv ≫ p
  have nz : ∃ i, biproduct.ι V i ≫ f ≠ 0 := by
    by_contra! h
    have z : f = 0 := biproduct.hom_ext' _ _ (fun i ↦ by simpa using h i)
    apply id_nonzero X
    apply (cancel_epi (e.inv ≫ p)).1
    simpa [f] using z
  let i := nz.choose
  let := hV i
  let g := biproduct.ι V i ≫ f
  have : IsIso g := isIso_of_hom_simple nz.choose_spec
  refine IsSplitEpi.mk' ⟨inv g ≫ biproduct.ι V i ≫ e.inv, ?_⟩
  simp [g, f, Category.assoc]

end CatLib
