/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Finitely many objects that reach all objects of a finite semisimple 2-category.
-/
public import CatLib.TwoCategory.Classification.WeakEquivalence
public import CatLib.CategoryTheory.Bicategory.HomModule.Condensed

@[expose] public section
/-!
# Objects that reach all objects

* `CatLib.HigherCategory.MultifusionClassification.exists_hom_of_generates`: finitely many objects of a
  generating family have a 1-morphism that is not zero to every object that is not zero.
-/

universe w u

open CategoryTheory Limits Bicategory CatLib.TwoCategory LinearTwoCat

namespace CatLib.HigherCategory.MultifusionClassification

variable {k : Type w} [Field k]

/-- A 1-morphism from a condensate of sums of a family is zero if its composites with the
1-morphisms from the objects of the family are zero. -/
theorem isZero_of_isCondensate {B : LinearTwoCat.{w, u} k} {α : Sort*} {p : α → B} {a b : B}
    (ha : B.IsCondensate p a) {l : a ⟶ b} (h : ∀ (j : α) (g : p j ⟶ a), IsZero (g ≫ l)) :
    IsZero l := by
  obtain ⟨n, j, f, g, s, r, hsum⟩ := ha
  have : (postcomp a l).Additive := ⟨fun {_ _ _ _} => CatLib.TwoCategory.LocallyAdditive.add_whiskerRight _ _ l⟩
  refine IsZero.of_iso ?_ (λ_ l).symm
  rw [IsZero.iff_id_eq_zero, ← Bicategory.id_whiskerRight, ← hsum]
  refine ((postcomp a l).map_sum _ _).trans (Finset.sum_eq_zero fun i _ => ?_)
  have h₁ : IsZero ((f i ≫ g i) ≫ l) :=
    (CatLib.TwoCategory.LocallyAdditive.isZero_whiskerLeft (f i) (h (j i) (g i))).of_iso (α_ _ _ _)
  refine ((postcomp a l).map_comp _ _).trans ?_
  exact (congrArg (· ≫ _) (h₁.eq_zero_of_tgt _)).trans zero_comp

/-- Finitely many objects of a generating family have a 1-morphism that is not zero to every object
that is not zero. -/
theorem exists_hom_of_generates [IsAlgClosed k] {B : LinearTwoCat.{w, u} k}
    (hB : IsFiniteSemisimpleTwoCategory B k) {α : Sort*} {p : α → B} (hp : B.Generates p) :
    ∃ (n : ℕ) (a : Fin n → α), ∀ b : B, ¬ IsZero (𝟙 b) →
      ∃ (j : Fin n) (g : p (a j) ⟶ b), ¬ IsZero g := by
  obtain ⟨c, hc⟩ := hB.exists_forall_retract
  obtain ⟨n, a, f, g, s, r, hsum⟩ := hp c
  refine ⟨n, a, fun b hb => ?_⟩
  by_contra! hcon
  obtain ⟨⟨l, r', ⟨η, ε, hηε⟩⟩⟩ := hc b
  have h₁ : IsZero l := isZero_of_isCondensate (p := fun j => p (a j)) ⟨n, id, f, g, s, r, hsum⟩
    fun j g => hcon j _
  refine hb ((IsZero.iff_id_eq_zero _).2 ?_)
  rw [← hηε, (CatLib.TwoCategory.LocallyAdditive.isZero_whiskerLeft r' h₁).eq_zero_of_tgt η, zero_comp]

end CatLib.HigherCategory.MultifusionClassification
