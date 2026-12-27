/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:45:43 +08:00
-/
module
public import CatLib.CategoryTheory.Semisimple.Schur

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
/-- A map to a simple object splits as soon as one simple summand
maps nontrivially to the target and Schur's lemma holds there. -/
theorem HasSimpleBiproduct.isSplitEpi {C : Type*} [Category* C] [Preadditive C]
    {P X : C} (hP : HasSimpleBiproduct P) [Simple X] {p : P ⟶ X} (hp : p ≠ 0)
    (schur : ∀ {S : C}, Simple S → ∀ {f : S ⟶ X}, f ≠ 0 → IsIso f) :
    IsSplitEpi p := by
  obtain ⟨n, V, q, i, hs, -, total⟩ := hP.exists_total
  obtain ⟨j, hj⟩ : ∃ j, i j ≫ p ≠ 0 := by
    by_contra! h
    apply hp
    rw [← Category.id_comp p, ← total, Preadditive.sum_comp]
    simp [h]
  have := schur (hs j) hj
  exact IsSplitEpi.mk' ⟨inv (i j ≫ p) ≫ i j, by rw [Category.assoc, IsIso.inv_hom_id]⟩

theorem HasSchurDecomposition.isSplitEpi_of_nonzero {C : Type*} [Category* C]
    [Preadditive C] [HasSchurDecomposition C] {P X : C} [Simple X] {p : P ⟶ X}
    (hp : p ≠ 0) : IsSplitEpi p :=
  (HasSimpleBiproducts.decompose P).isSplitEpi hp fun hS => isIso_of_ne_zero hS ‹_›

/-- Any epimorphism from a finite sum of simples onto a simple object splits. -/
theorem IsFiniteSemisimple.isSplitEpi {C : Type*} [Category* C] [Abelian C]
    {P X : C} (hP : IsFiniteSemisimple P) [Simple X] (p : P ⟶ X) [Epi p] : IsSplitEpi p := by
  refine ((hasSimpleBiproduct_iff _).mpr hP).isSplitEpi ?_ (fun {S} hS {f} h => isIso_of_hom_simple h)
  intro h
  apply id_nonzero X
  apply (cancel_epi p).mp
  simp [h]

end CatLib
