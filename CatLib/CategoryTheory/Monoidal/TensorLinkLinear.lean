/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:45:30 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorLinkNormalization
public import Mathlib.CategoryTheory.Monoidal.Linear

/-! # Closure of intertwining morphisms under linear operations -/

@[expose] public section
noncomputable section
namespace CatLib.TensorLink
open CategoryTheory MonoidalCategory Category
open scoped Classical
set_option maxHeartbeats 950000
set_option backward.defeqAttrib.useBackward true
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} {A B U V X Y Z W : C} {A' B' U' V' X' Y' Z' W' : D}
set_option backward.isDefEq.respectTransparency false
variable {P : TensorLink F X X'} {Q : TensorLink F Y Y'} {R : TensorLink F Z Z'}
    {f : X ⟶ Y} {g : X' ⟶ Y'} {a : Y ⟶ Z} {b : Y' ⟶ Z'}

theorem Lifts.comp (h : P.Lifts Q f) (t : Q.Lifts R a) : P.Lifts R (f ≫ a) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,t⟩ := t
  exact ⟨_,h.comp t⟩

theorem lift_id (P : TensorLink F X X') : P.Lifts P (𝟙 X) := ⟨_,P.identity⟩

variable [Preadditive C] [Preadditive D] [MonoidalPreadditive C] [MonoidalPreadditive D]
    [F.Additive]

theorem lift_zero (P : TensorLink F X X') (Q : TensorLink F Y Y') :
    P.Lifts Q 0 := ⟨0,by intro A; simp⟩

theorem Lifts.add {a : X ⟶ Y} (h : P.Lifts Q f) (t : P.Lifts Q a) :
    P.Lifts Q (f + a) := by
  obtain ⟨g,h⟩ := h
  obtain ⟨b,t⟩ := t
  refine ⟨g + b,?_⟩
  intro A
  simp only [MonoidalPreadditive.whiskerLeft_add,Preadditive.add_comp,h A,t A,F.map_add,
    Preadditive.comp_add]

theorem lift_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y))
    (h : ∀ i, P.Lifts Q (f i)) : P.Lifts Q (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact P.lift_zero Q
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

variable {k : Type*} [Field k] [Linear k C] [Linear k D] [MonoidalLinear k C]
    [MonoidalLinear k D] [F.Linear k]

omit [F.Additive] in
theorem Lifts.smul (h : P.Lifts Q f) (r : k) : P.Lifts Q (r • f) := by
  obtain ⟨g,h⟩ := h
  refine ⟨r • g,?_⟩
  intro A
  simp only [MonoidalLinear.whiskerLeft_smul,Linear.smul_comp,h A,F.map_smul,Linear.comp_smul]

end CatLib.TensorLink
