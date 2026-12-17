/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:33:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BraidPadding

/-! # Placing a parenthesized word in a repeated tensor power

A placement extends an already flattened prefix. This makes the
associator invisible and reduces an elementary crossing to the
rightmost generator, even in a non-strict category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory BraidedCategory BraidPadding ArtinBraid
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type*} [Category* C] [MonoidalCategory C] {T : C}

inductive Word (C : Type*) where
  | nil
  | atom (X : C)
  | pair (A B : Word C)

@[reducible] def Word.obj : Word C → C
  | .nil => 𝟙_ C
  | .atom X => X
  | .pair A B => A.obj ⊗ B.obj

abbrev Slots (T : C) := ∀ X : C, Set (X ⟶ T)

variable (P : Slots T)

inductive Place : (m : ℕ) → (A : Word C) → (n : ℕ) → (word T m ⊗ A.obj ⟶ word T n) → Prop where
  | nil (m : ℕ) : Place m .nil m (ρ_ _).hom
  | atom (m : ℕ) (X : C) {i : X ⟶ T} : i ∈ P X → Place m (.atom X) (m+1) (word T m ◁ i)
  | pair {m k n : ℕ} {A B : Word C} {f g} : Place m A k f → Place k B n g →
      Place m (.pair A B) n ((α_ _ _ _).inv ≫ f ▷ B.obj ≫ g)

variable {P} {m k n : ℕ} {A B : Word C}

namespace Place

theorem le {f} (h : Place P m A n f) : m ≤ n := by
  induction h with
  | nil => exact le_rfl
  | atom => exact Nat.le_succ _
  | pair _ _ ha hb => exact ha.trans hb

theorem split {f} (h : Place P m A n f) (hp : ∀ X i, i ∈ P X → ∃ j, i ≫ j = 𝟙 _) :
    ∃ g, f ≫ g = 𝟙 _ := by
  induction h with
  | nil => exact ⟨_,Iso.hom_inv_id _⟩
  | atom m X hi =>
    obtain ⟨j,hj⟩ := hp _ _ hi
    exact ⟨word T m ◁ j,by rw [← whiskerLeft_comp,hj,whiskerLeft_id]⟩
  | @pair m k n A B f g _ _ ha hb =>
    obtain ⟨a,ea⟩ := ha
    obtain ⟨b,eb⟩ := hb
    refine ⟨b ≫ a ▷ B.obj ≫ (α_ _ _ _).hom,?_⟩
    rw [Category.assoc,Category.assoc,← Category.assoc g,eb,Category.id_comp,
      ← Category.assoc (f ▷ _),← comp_whiskerRight,ea,id_whiskerRight,Category.id_comp,
      Iso.inv_hom_id]

theorem finite (hp : ∀ X, (P X).Finite) (A : Word C) (m n : ℕ) :
    {f | Place P m A n f}.Finite := by
  induction A generalizing m n with
  | nil =>
    by_cases e : m = n
    · subst n
      apply (Set.finite_singleton (ρ_ (word T m)).hom).subset
      rintro f (h : Place P _ _ _ _)
      cases h
      rfl
    · apply Set.finite_empty.subset
      rintro f (h : Place P _ _ _ _)
      cases h
      contradiction
  | atom X =>
    by_cases e : m+1 = n
    · subst n
      apply ((hp X).image (fun i => word T m ◁ i)).subset
      rintro f (h : Place P _ _ _ _)
      cases h with
      | atom _ _ hi => exact ⟨_,hi,rfl⟩
    · apply Set.finite_empty.subset
      rintro f (h : Place P _ _ _ _)
      cases h
      contradiction
  | pair A B ha hb =>
    let S (k : ℕ) := Set.image2 (fun (f : word T m ⊗ A.obj ⟶ word T k)
        (g : word T k ⊗ B.obj ⟶ word T n) => (α_ _ _ _).inv ≫ f ▷ B.obj ≫ g)
      {f | Place P m A k f} {g | Place P k B n g}
    have hS : (⋃ k ∈ Set.Iic n, S k).Finite :=
      (Set.finite_Iic _).biUnion (fun k _ => (ha m k).image2 _ (hb k n))
    apply hS.subset
    rintro f (h : Place P _ _ _ _)
    cases h with
    | pair hf hg => exact Set.mem_biUnion hg.le ⟨_,hf,_,hg,rfl⟩

end Place

end CatLib.Frobenius.Alexander
