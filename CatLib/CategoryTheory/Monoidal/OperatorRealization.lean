/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:09:08 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.InternalHomOperators
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Realizing a two-sided contraction by commuting operators

For `l : U ⟶ U ⊗ X` and `r : V ⊗ X ⟶ V`, the operator
`z ↦ l ≫ z ▷ X ≫ r` on `Hom(U,V)` is realized on the internal Hom
`W = ᘁU ⊗ V`. Its two operator families are parametrized by `X` and
`Xᘁ` and the product is evaluated at the canonical cup. This construction
uses only duality and the symmetry of the two iterated maps.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false

namespace OperatorDuality
variable {C : Type*} [Category* C] [MonoidalCategory C] {U V X : C} [HasLeftDual U]

/-- The canonical bijection `Hom(U,V) ≃ Hom(𝟙,ᘁU ⊗ V)`. -/
def points (U V : C) [HasLeftDual U] : (U ⟶ V) ≃ (𝟙_ C ⟶ (ᘁU : C) ⊗ V) :=
  (Iso.homCongr (ρ_ U).symm (Iso.refl V)).trans (tensorLeftHomEquiv _ (ᘁU) U V)

/-- Evaluating the point of `z` gives `z` after the right unitor. -/
@[reassoc] theorem points_eval (z : U ⟶ V) :
    U ◁ points U V z ≫ eval U V = (ρ_ U).hom ≫ z := by
  rw [← uncurry_eq]
  change (tensorLeftHomEquiv _ _ _ _).symm (tensorLeftHomEquiv _ _ _ _
    ((ρ_ U).hom ≫ z ≫ 𝟙 V)) = _
  rw [Equiv.symm_apply_apply, Category.comp_id]

@[simp] theorem points_zero [Preadditive C] [MonoidalPreadditive C] :
    points U V (0 : U ⟶ V) = 0 := by
  apply eval_ext
  rw [points_eval]
  simp

variable [SymmetricCategory C]

omit [HasLeftDual U] in
/-- Whiskering the coaction by the unit recovers `l` after unitors. -/
@[reassoc] theorem coactLeft_unit (l : U ⟶ U ⊗ X) :
    coactLeft l (𝟙_ C) ≫ (ρ_ U).hom ▷ X = (ρ_ U).hom ≫ l := by
  rw [coactLeft, swap, braiding_tensorUnit_right, ← rightUnitor_naturality]
  monoidal

/-- The coaction from `l` followed by the action from `r` realizes the
two-sided contraction on global points. -/
theorem points_contraction (l : U ⟶ U ⊗ X) (r : V ⊗ X ⟶ V) (z : U ⟶ V) :
    points U V (l ≫ z ▷ X ≫ r) = points U V z ≫ pre V l ≫ post U r := by
  apply eval_ext
  rw [points_eval]
  have h : U ◁ points U V z ≫ coactRight U (pre V l) ≫ actRight U (post U r) ≫ eval U V =
      (ρ_ U).hom ≫ l ≫ z ▷ X ≫ r := by
    rw [post_eval, pre_eval_assoc, coactLeft_natural_assoc, ← comp_whiskerRight_assoc,
      points_eval, comp_whiskerRight, Category.assoc, coactLeft_unit_assoc]
  rw [← h, coactRight, actRight]
  simp only [whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]

end OperatorDuality

open OperatorDuality

/-- Realization of the contraction on `Hom(U,V)` as a cup evaluation of
commuting operators on an object of the category. The point map is an
injection preserving zero, so the identity detects nonvanishing. -/
theorem exists_commuting_operators {C : Type*} [Category* C] [MonoidalCategory C]
    [SymmetricCategory C] [Preadditive C] [MonoidalPreadditive C]
    {U V X : C} [HasLeftDual U] [HasRightDual X] (l : U ⟶ U ⊗ X) (r : V ⊗ X ⟶ V)
    (hl : l ≫ l ▷ X ≫ rightSwap X U = l ≫ l ▷ X)
    (hr : rightSwap X V ≫ r ▷ X ≫ r = r ▷ X ≫ r) :
    ∃ (W : C) (a : W ⊗ X ⟶ W) (b : W ⊗ (Xᘁ : C) ⟶ W) (ι : (U ⟶ V) → (𝟙_ C ⟶ W)),
      OperatorsCommute a a ∧ OperatorsCommute b b ∧ OperatorsCommute a b ∧
      Function.Injective ι ∧ ι 0 = 0 ∧ ∀ z, ι (l ≫ z ▷ X ≫ r) =
        ι z ≫ operatorValue (operatorProduct a b) (η_ X (Xᘁ)) := by
  let W := (ᘁU : C) ⊗ V
  let := exactPairing_swap X (Xᘁ)
  let a := post U r
  let c := pre V l
  let b := (tensorRightHomEquiv W (Xᘁ) X W).symm c
  have hc : tensorRightHomEquiv W (Xᘁ) X W b = c := Equiv.apply_symm_apply _ _
  have comm := commute_of_coaction a b c hc (post_pre l r)
  refine ⟨W, a, b, points U V, post_commute U r ((operatorsCommute_self_iff r).mpr hr),
    commute_self_of_coaction b c hc (pre_symmetric V l hl), comm,
    (points U V).injective, points_zero, fun z => ?_⟩
  rw [value_cup a b comm, hc]
  exact points_contraction l r z

end CatLib
