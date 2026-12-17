/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:50:17 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Preadditive.Basic

/-! # Sequential localization at an endomorphism

The map from stage `n` is a formal denominator of degree `n`.
A morphism from a finitely presentable object dies in the colimit
only if some finite power of the endomorphism kills it.
-/

@[expose] public section
noncomputable section
namespace CatLib.EndLocalization
open CategoryTheory MonoidalCategory MonoidalClosed Limits
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] {R X Y : C} (t : End R)

/-- The constant sequence of objects with transition map `t`. -/
def sequence : ℕ ⥤ C where
  obj _ := R
  map {i j} _ := (t ^ (j - i)).asHom
  map_id i := by simp
  map_comp {i j k} f g := by
    have := leOfHom f
    have := leOfHom g
    rw [show k-i = (k-j) + (j-i) by omega, pow_add]
    rfl

variable [HasColimitsOfShape ℕ C]

abbrev obj := colimit (sequence t)
abbrev stage (n : ℕ) : R ⟶ obj t := colimit.ι (sequence t) n

@[reassoc] theorem step (n : ℕ) : t.asHom ≫ stage t (n+1) = stage t n := by
  have e := colimit.w (sequence t) (homOfLE (n.le_add_right 1))
  change (t ^ (n + 1 - n)).asHom ≫ _ = _ at e
  simpa using e

theorem survives [Preadditive C] [IsFinitelyPresentable.{0} X] (x : X ⟶ R)
    (h : ∀ n : ℕ, x ≫ (t ^ n).asHom ≠ 0) : x ≫ stage t 0 ≠ 0 := by
  intro hz
  obtain ⟨n, u, v, he⟩ := IsFinitelyPresentable.exists_eq_of_isColimit
    (colimit.isColimit (sequence t)) (i := 0) (j := 0) x 0
      (hz.trans (by simp))
  change x ≫ (t ^ (n-0)).asHom = _ at he
  rw [Nat.sub_zero, zero_comp] at he
  exact h n he

theorem ext {f g : obj t ⟶ Y} (h : ∀ n, stage t n ≫ f = stage t n ≫ g) : f = g :=
  colimit.hom_ext h

theorem descend (f : ℕ → (R ⟶ Y)) (h : ∀ n, t.asHom ≫ f (n+1) = f n) :
    ∃ u : obj t ⟶ Y, ∀ n, stage t n ≫ u = f n := by
  let s : Cocone (sequence t) := {
    pt := Y
    ι := NatTrans.ofSequence f (by
      intro n
      change (t ^ (n + 1 - n)).asHom ≫ f (n+1) = f n ≫ 𝟙 Y
      simpa using h n) }
  exact ⟨colimit.desc _ s, fun n => colimit.ι_desc s n⟩

variable [MonoidalCategory C] [MonoidalClosed C]

theorem left_ext {f g : X ⊗ obj t ⟶ Y}
    (h : ∀ n, X ◁ stage t n ≫ f = X ◁ stage t n ≫ g) : f = g := by
  apply curry_injective
  apply ext t
  intro n
  rw [← curry_natural_left, ← curry_natural_left, h]

theorem left_descend (f : ℕ → (X ⊗ R ⟶ Y)) (h : ∀ n, X ◁ t.asHom ≫ f (n+1) = f n) :
    ∃ u : X ⊗ obj t ⟶ Y, ∀ n, X ◁ stage t n ≫ u = f n := by
  obtain ⟨u,hu⟩ := descend t (fun n => curry (f n)) (fun n => by rw [← curry_natural_left, h])
  exact ⟨uncurry u, fun n => by rw [← uncurry_natural_left, hu, uncurry_curry]⟩

variable [BraidedCategory C]

theorem right_ext {f g : obj t ⊗ X ⟶ Y}
    (h : ∀ n, stage t n ▷ X ≫ f = stage t n ▷ X ≫ g) : f = g := by
  apply (cancel_epi (β_ X (obj t)).hom).mp
  apply left_ext t
  intro n
  rw [BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_right_assoc, h]

theorem right_descend (f : ℕ → (R ⊗ X ⟶ Y)) (h : ∀ n, t.asHom ▷ X ≫ f (n+1) = f n) :
    ∃ u : obj t ⊗ X ⟶ Y, ∀ n, stage t n ▷ X ≫ u = f n := by
  obtain ⟨u,hu⟩ := left_descend t (fun n => (β_ X R).hom ≫ f n) (fun n => by
    rw [BraidedCategory.braiding_naturality_right_assoc, h])
  refine ⟨(β_ X (obj t)).inv ≫ u, fun n => ?_⟩
  apply (cancel_epi (β_ X R).hom).mp
  rw [← BraidedCategory.braiding_naturality_right_assoc, Iso.hom_inv_id_assoc, hu]

theorem tensor_ext {f g : obj t ⊗ obj t ⟶ Y}
    (h : ∀ i j, (stage t i ⊗ₘ stage t j) ≫ f = (stage t i ⊗ₘ stage t j) ≫ g) : f = g := by
  apply right_ext t
  intro i
  apply left_ext t
  intro j
  rw [← Category.assoc, ← Category.assoc, ← tensorHom_def', h]

theorem tensor_descend (f : ℕ → ℕ → (R ⊗ R ⟶ Y))
    (l : ∀ i j, t.asHom ▷ R ≫ f (i+1) j = f i j)
    (r : ∀ i j, R ◁ t.asHom ≫ f i (j+1) = f i j) :
    ∃ u : obj t ⊗ obj t ⟶ Y, ∀ i j, (stage t i ⊗ₘ stage t j) ≫ u = f i j := by
  choose g hg using fun i => left_descend t (f i) (r i)
  obtain ⟨u,hu⟩ := right_descend t g (fun i => by
    apply left_ext t
    intro j
    rw [whisker_exchange_assoc, hg, hg, l])
  exact ⟨u, fun i j => by rw [tensorHom_def', Category.assoc, hu, hg]⟩

end CatLib.EndLocalization
