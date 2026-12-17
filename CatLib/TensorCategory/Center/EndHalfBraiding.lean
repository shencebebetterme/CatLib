/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:55:51 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Center

/-! # Recognizing the half-braiding by evaluation

The comparison moving a tensor factor through the induction end is characterized
by its composites with the universal evaluation. This characterization controls
naturality and tensor compatibility.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CategoryTheory CategoryTheory.MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] {E V : C}
  (ev : tensorLeft E ⟶ tensorRight V) (c : ∀ T : C, E ⊗ T ≅ T ⊗ E)

set_option backward.isDefEq.respectTransparency false

/-- The half-braiding of a central object with the tensor unit is the
canonical composite of the two unit constraints. -/
theorem halfBraiding_unit (X : Center C) :
    (X.2.β (𝟙_ C)).hom = (ρ_ X.1).hom ≫ (λ_ X.1).inv := by
  calc
    _ = (β_ X (𝟙_ (Center C))).hom.f := rfl
    _ = _ := by
      rw [braiding_tensorUnit_right, Center.comp_f, Center.rightUnitor_hom_f, Center.leftUnitor_inv_f]

/-- Evaluation distinguishes morphisms into an object of the form T ⊗ E. -/
def DetectsTensorEnd : Prop := ∀ {A T : C} (f g : A ⟶ T ⊗ E),
  (∀ U, f ▷ U ≫ (α_ T E U).hom ≫ T ◁ ev.app U =
    g ▷ U ≫ (α_ T E U).hom ≫ T ◁ ev.app U) → f = g

/-- The characterization of the crossing by the universal evaluation. -/
def CrossingEvaluation : Prop := ∀ T U, (c T).hom ▷ U ≫ (α_ T E U).hom ≫ T ◁ ev.app U =
  (α_ E T U).hom ≫ ev.app (T ⊗ U) ≫ (α_ T U V).hom

private theorem evaluation_natural {X Y : C} (f : X ⟶ Y) :
    E ◁ f ≫ ev.app Y = ev.app X ≫ f ▷ V := ev.naturality f

theorem crossing_natural (det : DetectsTensorEnd ev) (hc : CrossingEvaluation ev c)
    {T S : C} (a : T ⟶ S) :
    (E ◁ a) ≫ (c S).hom = (c T).hom ≫ (a ▷ E) := by
  apply det
  intro U
  simp only [comp_whiskerRight, Category.assoc]
  rw [hc S U, associator_naturality_middle_assoc, reassoc_of% (evaluation_natural ev (a ▷ U)),
    associator_naturality_left]
  calc
    _ = ((α_ E T U).hom ≫ ev.app (T ⊗ U) ≫ (α_ T U V).hom) ≫ a ▷ (U ⊗ V) := by simp
    _ = _ := by
      rw [← hc T U]
      simp only [Category.assoc, associator_naturality_left_assoc]
      exact (c T).hom ▷ U ≫= ((α_ T E U).hom ≫= whisker_exchange a (ev.app U))

/-- The evaluation of a natural family is unchanged when the last three
factors are reassociated. -/
private theorem evaluation_associator (T S U : C) :
    ev.app ((T ⊗ S) ⊗ U) =
      E ◁ (α_ T S U).hom ≫ ev.app (T ⊗ (S ⊗ U)) ≫ (α_ T S U).inv ▷ V := by
  rw [← Category.assoc, evaluation_natural, Category.assoc, ← comp_whiskerRight]
  simp

theorem crossing_monoidal (det : DetectsTensorEnd ev) (hc : CrossingEvaluation ev c) (T S : C) :
    (c (T ⊗ S)).hom =
      (α_ E T S).inv ≫ ((c T).hom ▷ S) ≫ (α_ T E S).hom ≫ (T ◁ (c S).hom) ≫ (α_ T S E).inv := by
  apply det
  intro U
  rw [hc, evaluation_associator ev T S U]
  have h₁ := hc T (S ⊗ U)
  have h₂ := hc S U
  calc
    _ = ((α_ E T S).inv ▷ U) ≫ (α_ (E ⊗ T) S U).hom ≫
        ((α_ E T (S ⊗ U)).hom ≫ ev.app (T ⊗ (S ⊗ U)) ≫ (α_ T (S ⊗ U) V).hom) ≫
        T ◁ ((α_ S U V).hom) ≫ (α_ T S (U ⊗ V)).inv := by monoidal
    _ = ((α_ E T S).inv ▷ U) ≫ (α_ (E ⊗ T) S U).hom ≫
        ((c T).hom ▷ (S ⊗ U) ≫ (α_ T E (S ⊗ U)).hom ≫ T ◁ ev.app (S ⊗ U)) ≫
        T ◁ ((α_ S U V).hom) ≫ (α_ T S (U ⊗ V)).inv := by rw [h₁]
    _ = ((α_ E T S).inv ▷ U) ≫ (α_ (E ⊗ T) S U).hom ≫
        (c T).hom ▷ (S ⊗ U) ≫ (α_ T E (S ⊗ U)).hom ≫ T ◁ (α_ E S U).inv ≫
        T ◁ ((α_ E S U).hom ≫ ev.app (S ⊗ U) ≫ (α_ S U V).hom) ≫
        (α_ T S (U ⊗ V)).inv := by monoidal
    _ = _ := by rw [← h₂]; monoidal

/-- An isomorphism satisfying the crossing equation gives a central structure. -/
def halfBraidingOfEvaluation (det : DetectsTensorEnd ev) (hc : CrossingEvaluation ev c) : HalfBraiding E where
  β := c
  naturality := crossing_natural ev c det hc
  monoidal := crossing_monoidal ev c det hc

end CatLib.FusionCenter
