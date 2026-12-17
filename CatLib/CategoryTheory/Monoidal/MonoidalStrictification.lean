/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.CategoryTheory.Bicategory.SingleObj
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.InducedCategory
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Strictification by words of objects (EGNO 2.8.5) -/

@[expose] public section
noncomputable section
universe v u
open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib.Strictification
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Evaluate a word from the right, with the tensor unit at its end. -/
@[reducible] def eval : List C → C
  | [] => 𝟙_ C
  | X :: w => X ⊗ eval w

/-- Rebracket two evaluated words into the evaluation of their concatenation. -/
def appendIso : (x y : List C) → eval x ⊗ eval y ≅ eval (x ++ y)
  | [], y => λ_ (eval y)
  | a :: x, y => α_ a (eval x) (eval y) ≪≫ whiskerLeftIso a (appendIso x y)

private theorem cons_transport (a : C) {x y : List C} (e : x = y) :
    eqToHom (congrArg eval (congrArg (List.cons a) e)) = a ◁ eqToHom (congrArg eval e) := by
  cases e
  simp [eval]

private theorem append_assoc_hom (x y z : List C) :
    (appendIso x y).hom ▷ eval z ≫ (appendIso (x++y) z).hom ≫
        eqToHom (congrArg eval (List.append_assoc x y z)) =
      (α_ (eval x) (eval y) (eval z)).hom ≫ eval x ◁ (appendIso y z).hom ≫ (appendIso x (y++z)).hom := by
  induction x with
  | nil =>
    change (λ_ (eval y)).hom ▷ eval z ≫ (appendIso y z).hom ≫ 𝟙 _ =
      (α_ (𝟙_ C) (eval y) (eval z)).hom ≫ (𝟙_ C) ◁ (appendIso y z).hom ≫ (λ_ _).hom
    simp
  | cons a x ih =>
    change ((α_ a (eval x) (eval y)).hom ≫ a ◁ (appendIso x y).hom) ▷ eval z ≫
      ((α_ a _ _).hom ≫ a ◁ (appendIso (x++y) z).hom) ≫ eqToHom (congrArg eval (congrArg (List.cons a) (List.append_assoc x y z))) =
      (α_ (a ⊗ eval x) _ _).hom ≫ (a ⊗ eval x) ◁ (appendIso y z).hom ≫ (α_ a _ _).hom ≫ a ◁ (appendIso x (y++z)).hom
    rw [cons_transport a (List.append_assoc x y z)]
    simp only [comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle_assoc]
    simp only [← whiskerLeft_comp]
    rw [ih]
    simp only [whiskerLeft_comp]
    monoidal

private theorem append_assoc_transport (x y z : List C) :
    eqToHom (congrArg eval (List.append_assoc x y z)) =
      (appendIso (x ++ y) z).inv ≫ (appendIso x y).inv ▷ eval z ≫
      (α_ (eval x) (eval y) (eval z)).hom ≫ eval x ◁ (appendIso y z).hom ≫ (appendIso x (y ++ z)).hom := by
  rw [← append_assoc_hom x y z]
  simp

private theorem append_right_unit (x : List C) :
    (appendIso x []).hom ≫ eqToHom (congrArg eval (List.append_nil x)) = (ρ_ (eval x)).hom := by
  induction x with
  | nil =>
    change (λ_ (𝟙_ C)).hom ≫ 𝟙 _ = (ρ_ (𝟙_ C)).hom
    monoidal
  | cons a x ih =>
    change ((α_ a (eval x) (𝟙_ C)).hom ≫ a ◁ (appendIso x []).hom) ≫
      eqToHom (congrArg eval (congrArg (List.cons a) (List.append_nil x))) = _
    rw [cons_transport a (List.append_nil x), Category.assoc, ← whiskerLeft_comp, ih]
    change _ = (ρ_ (a ⊗ eval x)).hom
    monoidal

/-- Objects of the strictification are words. Arrows are ordinary morphisms
between their evaluations in the original category. -/
abbrev Words (C : Type u) [Category.{v} C] [MonoidalCategory C] :=
  InducedCategory C (eval (C := C))

/-- Evaluation is fully faithful by the definition of the arrows in the word category. -/
abbrev evaluation (C : Type u) [Category.{v} C] [MonoidalCategory C] : Words C ⥤ C :=
  inducedFunctor eval

instance wordTensorStruct : MonoidalCategoryStruct (Words C) where
  tensorObj x y := List.append x y
  tensorUnit := []
  whiskerLeft x _ _ f := InducedCategory.homMk ((appendIso x _).inv ≫ eval x ◁ f.hom ≫ (appendIso x _).hom)
  whiskerRight f y := InducedCategory.homMk ((appendIso _ y).inv ≫ f.hom ▷ eval y ≫ (appendIso _ y).hom)
  tensorHom f g := InducedCategory.homMk ((appendIso _ _).inv ≫ (f.hom ⊗ₘ g.hom) ≫ (appendIso _ _).hom)
  associator x y z := eqToIso (List.append_assoc x y z)
  leftUnitor x := eqToIso (List.nil_append x)
  rightUnitor x := eqToIso (List.append_nil x)

def evaluationData : Monoidal.InducingFunctorData (evaluation C) where
  μIso := appendIso
  εIso := Iso.refl _
  whiskerLeft_eq := by intros; rfl
  whiskerRight_eq := by intros; rfl
  tensorHom_eq := by intros; rfl
  associator_eq x y z := by
    change (evaluation C).map (eqToHom (List.append_assoc x y z)) = _
    rw [eqToHom_map]
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id, id_tensorHom, Category.assoc]
    exact append_assoc_transport x y z
  leftUnitor_eq x := by
    change (evaluation C).map (eqToHom (List.nil_append x)) = _
    rw [eqToHom_map]
    change 𝟙 _ = (((λ_ (eval x)).symm ≪≫ ((Iso.refl (𝟙_ C)).symm ⊗ᵢ .refl (eval x))) ≪≫ λ_ (eval x)).hom
    simp
  rightUnitor_eq x := by
    change (evaluation C).map (eqToHom (List.append_nil x)) = _
    rw [eqToHom_map]
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, Iso.refl_inv]
    change eqToHom (congrArg eval (List.append_nil x)) = ((appendIso x []).inv ≫ (𝟙 (eval x) ⊗ₘ 𝟙 (𝟙_ C))) ≫ (ρ_ (eval x)).hom
    rw [id_tensorHom_id, Category.comp_id, ← append_right_unit x]
    simp

instance wordMonoidal : MonoidalCategory (Words C) := Monoidal.induced (evaluation C) evaluationData
instance evaluationMonoidal : (evaluation C).Monoidal := Monoidal.fromInducedMonoidal _ evaluationData

instance wordStrict : Bicategory.Strict (MonoidalSingleObj (Words C)) where
  id_comp := fun x => List.nil_append x
  comp_id := fun x => List.append_nil x
  assoc := fun x y z => List.append_assoc x y z
  leftUnitor_eqToIso := fun _ => rfl
  rightUnitor_eqToIso := fun _ => rfl
  associator_eqToIso := fun _ _ _ => rfl

instance evaluationEssSurj : (evaluation C).EssSurj where
  mem_essImage X := ⟨[X], ⟨ρ_ X⟩⟩

/-- EGNO 2.8.5. Evaluation is a strong monoidal equivalence from the strict
word category to the given monoidal category, with the same object and morphism universes. -/
noncomputable def strictMonoidalEquivalence (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    Words C ≌ C := by
  let : (evaluation C).IsEquivalence := {}
  exact (evaluation C).asEquivalence

instance strictMonoidalEquivalence_functor : (strictMonoidalEquivalence C).functor.Monoidal :=
  inferInstanceAs (evaluation C).Monoidal

instance strictMonoidalEquivalence_inverse : (strictMonoidalEquivalence C).inverse.Monoidal :=
  (strictMonoidalEquivalence C).inverseMonoidal

/-- The unit and counit of the equivalence are monoidal natural isomorphisms. -/
theorem strictMonoidalEquivalence_isMonoidal : (strictMonoidalEquivalence C).IsMonoidal := by
  let e := strictMonoidalEquivalence C
  let := e.inverseMonoidal
  exact (inferInstance : e.IsMonoidal)

end CatLib.Strictification
