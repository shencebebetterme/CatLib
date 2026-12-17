/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:14:40 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.TestSummands

/-! # Inner inverses from Schur's lemma on indecomposables

A nonzero entry between indecomposable summands supplies a pivot.
Removing the pivot lowers the dimension of the space of endomorphisms
factoring through the map. This implements elimination without choosing
a decomposition of the entire category into matrix blocks.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] [Linear k C] [∀ X : C, FiniteDimensional k (X ⟶ X)]
    {X Y : C}

/-- Every nonzero map between indecomposable objects is an isomorphism. -/
def SchurOnIndecomposables (C : Type*) [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] : Prop :=
  ∀ ⦃A B : C⦄, Indecomposable A → Indecomposable B → ∀ f : A ⟶ B, f ≠ 0 → IsIso f

include k in
theorem exists_pivot (h : SchurOnIndecomposables C) (f : X ⟶ Y) (ne : f ≠ 0) :
    ∃ v : Y ⟶ X, v ≠ 0 ∧ v ≫ f ≫ v = v := by
  obtain ⟨A,a,r,hr⟩ := nonzero_on_source k f ne
  obtain ⟨B,b,s,hs⟩ := nonzero_on_target k _ hr
  let g := (r.i ≫ f) ≫ s.r
  have : IsIso g := h a b g hs
  refine ⟨s.r ≫ inv g ≫ r.i, ?_, ?_⟩
  · intro z
    have e := congrArg (fun v => s.i ≫ v ≫ r.r) z
    have zero : inv g = 0 := by
      simpa only [Category.assoc, r.retract, s.retract_assoc, Category.comp_id,
        zero_comp, comp_zero] using e
    exact hs (by change g = 0; rw [← Category.id_comp g, ← IsIso.hom_inv_id g, zero]; simp)
  · have eq : r.i ≫ f ≫ s.r ≫ inv g = 𝟙 A := by
      rw [← Category.assoc r.i, ← Category.assoc]
      exact IsIso.hom_inv_id g
    simp only [Category.assoc, reassoc_of% eq]

omit [HasBinaryBiproducts C] in
/-- Remove the component hit by a pivot. -/
theorem pivot_smaller (f : X ⟶ Y) (v : Y ⟶ X) (ne : v ≠ 0) (e : v ≫ f ≫ v = v) :
    Module.finrank k (LinearMap.range (Linear.leftComp k X (f - f ≫ v ≫ f))) <
    Module.finrank k (LinearMap.range (Linear.leftComp k X f)) := by
  apply Submodule.finrank_lt_finrank_of_lt
  constructor
  · rintro _ ⟨g,rfl⟩
    exact ⟨g - v ≫ f ≫ g, by simp [Preadditive.comp_sub,Preadditive.sub_comp]⟩
  · intro le
    obtain ⟨g,hg⟩ := le (show f ≫ v ∈ LinearMap.range (Linear.leftComp k X f) from ⟨v,rfl⟩)
    change (f - f ≫ v ≫ f) ≫ g = f ≫ v at hg
    have z : v ≫ (f - f ≫ v ≫ f) = 0 := by
      rw [Preadditive.comp_sub, ← Category.assoc v, ← Category.assoc, Category.assoc v f v,
        e, sub_self]
    exact ne (by rw [← e, ← hg, ← Category.assoc, z, zero_comp])

include k in
theorem inner_inverse (h : SchurOnIndecomposables C) (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  induction f using WellFounded.induction
      (measure fun a : X ⟶ Y => Module.finrank k (LinearMap.range (Linear.leftComp k X a))).wf with
  | h f ih =>
    by_cases z : f = 0
    · exact ⟨0,by simp [z]⟩
    obtain ⟨v,ne,e⟩ := exists_pivot k h f z
    obtain ⟨g,hg⟩ := ih _ (pivot_smaller k f v ne e)
    refine ⟨v + (𝟙 Y - v ≫ f) ≫ g ≫ (𝟙 X - f ≫ v), ?_⟩
    have l : f ≫ (𝟙 Y - v ≫ f) = f - f ≫ v ≫ f := by simp [Preadditive.comp_sub]
    have r : (𝟙 X - f ≫ v) ≫ f = f - f ≫ v ≫ f := by simp [Preadditive.sub_comp]
    rw [Preadditive.add_comp, Preadditive.comp_add, Category.assoc (𝟙 Y - _),
      Category.assoc g, r, ← Category.assoc f (𝟙 Y - _), l, hg, add_sub_cancel]

end CatLib
