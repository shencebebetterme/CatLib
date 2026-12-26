/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Direct sums of 1-morphisms of a linear 2-category are preserved by composition.
-/
public import CatLib.CategoryTheory.Bicategory.Linear.Basic

@[expose] public section
/-! # Direct sums of 1-morphisms and composition -/

namespace CategoryTheory

open Limits

universe w w' v u

namespace Bicategory

variable (k : Type w) [Field k] {B : Type u} [Bicategory.{w', v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

include k

/-- In a linear 2-category, whiskering a zero 2-morphism on the left gives zero. -/
theorem LocallyLinear.whiskerLeft_zero {a b c : B} (f : a ⟶ b) (g h : b ⟶ c) :
    f ◁ (0 : g ⟶ h) = 0 := by
  have := LocallyLinear.whiskerLeft_smul (k := k) f (0 : k) (0 : g ⟶ h)
  rwa [zero_smul, zero_smul] at this

/-- In a linear 2-category, whiskering a zero 2-morphism on the right gives zero. -/
theorem LocallyLinear.zero_whiskerRight {a b c : B} (f g : a ⟶ b) (h : b ⟶ c) :
    (0 : f ⟶ g) ▷ h = 0 := by
  have := LocallyLinear.smul_whiskerRight (k := k) (0 : k) (0 : f ⟶ g) h
  rwa [zero_smul, zero_smul] at this

/-- In a linear 2-category, whiskering on the left commutes with finite sums of 2-morphisms. -/
theorem LocallyLinear.whiskerLeft_sum {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {J : Type*}
    (s : Finset J) (η : J → (g ⟶ h)) : f ◁ (∑ j ∈ s, η j) = ∑ j ∈ s, f ◁ η j :=
  map_sum (AddMonoidHom.mk' (fun θ : g ⟶ h => f ◁ θ)
    (LocallyLinear.whiskerLeft_add (k := k) f)) η s

/-- In a linear 2-category, whiskering on the right commutes with finite sums of 2-morphisms. -/
theorem LocallyLinear.sum_whiskerRight {a b c : B} {f g : a ⟶ b} {J : Type*} (s : Finset J)
    (η : J → (f ⟶ g)) (h : b ⟶ c) : (∑ j ∈ s, η j) ▷ h = ∑ j ∈ s, η j ▷ h :=
  map_sum (AddMonoidHom.mk' (fun θ : f ⟶ g => θ ▷ h)
    (fun θ θ' => LocallyLinear.add_whiskerRight (k := k) θ θ' h)) η s

/-- In a linear 2-category, composition with a 1-morphism `e` before and a 1-morphism `g` after
carries a direct sum of a finite family of 1-morphisms `F j` to a direct sum of the 1-morphisms
`e ≫ F j ≫ g`. -/
theorem exists_bicone_comp_comp {J : Type*} [Fintype J] {a b c d : B} (e : a ⟶ b) (g : c ⟶ d)
    {F : J → (b ⟶ c)} {t : Bicone F} (ht : t.IsBilimit) :
    ∃ t' : Bicone fun j => e ≫ F j ≫ g, Nonempty t'.IsBilimit ∧ t'.pt = e ≫ t.pt ≫ g := by
  classical
  let t' : Bicone fun j => e ≫ F j ≫ g :=
    { pt := e ≫ t.pt ≫ g
      π := fun j => e ◁ t.π j ▷ g
      ι := fun j => e ◁ t.ι j ▷ g
      ι_π := fun j j' => by
        rw [← whiskerLeft_comp, ← comp_whiskerRight]
        by_cases h : j = j'
        · subst h
          simp
        · rw [bicone_ι_π_ne t h, LocallyLinear.zero_whiskerRight k,
            LocallyLinear.whiskerLeft_zero k, dite_eq_right h] }
  refine ⟨t', ⟨isBilimitOfTotal t' ?_⟩, rfl⟩
  simp only [t', ← whiskerLeft_comp, ← comp_whiskerRight]
  have h : ∑ j, e ◁ (t.π j ≫ t.ι j) ▷ g = e ◁ (∑ j, t.π j ≫ t.ι j) ▷ g := by
    rw [LocallyLinear.sum_whiskerRight k, LocallyLinear.whiskerLeft_sum k]
  rw [h, IsBilimit.total ht, id_whiskerRight, whiskerLeft_id]

end Bicategory

end CategoryTheory
