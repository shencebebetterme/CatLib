/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:56:06 +08:00
-/
module

public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Presentable.Adjunction
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.Retracts
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-! # The category of objects with involution

The group of units of ℤ has two elements. Its single-object groupoid serves
as the indexing category, so limits, colimits, tensor products and internal
Homs are pointwise. A compact object with trivial involution remains compact
by the averaging retraction.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w
namespace Involutions

/-- The groupoid on one object with arrows 1 and -1. -/
abbrev B := SingleObj ℤˣ

abbrev star := SingleObj.star ℤˣ

variable {C : Type u} [Category.{v} C]

theorem hasSeparator [HasCoproducts.{0} C] [HasSeparator C] : HasSeparator (B ⥤ C) := by
  have : ((evaluation B C).obj star).Faithful := by
    constructor
    intro F G f g eq
    exact NatTrans.ext (funext fun _ => eq)
  exact HasSeparator.of_adjunction (evaluationAdjunctionRight C star)

variable [Preadditive C] (k : Type w) [Field k] [Linear k C]

section
variable [HasCoproducts.{0} C] [NeZero (2 : k)] (X : C)

/-- Averaging over the two summands of the free object gives a retraction
onto the copy of X with trivial involution. -/
def average :
    Retract ((Functor.const B).obj X) ((evaluationLeftAdjoint C star).obj X) where
  i :=
    { app := fun _ => (2 : k)⁻¹ •
        (Sigma.ι (fun _ : star ⟶ star => X) (1 : ℤˣ) +
         Sigma.ι (fun _ : star ⟶ star => X) (-1 : ℤˣ))
      naturality := by
        intro a b f
        cases a
        cases b
        change ℤˣ at f
        simp only [Functor.const_obj_map, evaluationLeftAdjoint_obj_map,
          Linear.smul_comp, Preadditive.add_comp, Sigma.ι_comp_desc]
        erw [Category.id_comp]
        rcases Int.units_eq_one_or f with rfl | rfl
        · rfl
        · exact congrArg ((2 : k)⁻¹ • ·) (add_comm _ _) }
  r := (evaluationAdjunctionRight C star).counit.app ((Functor.const B).obj X)
  retract := by
    ext a
    cases a
    simp only [NatTrans.comp_app, evaluationAdjunctionRight_counit_app_app, Functor.const_obj_map,
      Linear.smul_comp, Preadditive.add_comp, Sigma.ι_comp_desc, Functor.const_obj_obj, NatTrans.id_app]
    rw [← two_smul k, inv_smul_smul₀ (NeZero.ne (2 : k))]

end

include k in
theorem compact_const [HasColimitsOfSize.{0,0} C] [NeZero (2 : k)]
    (X : C) [IsFinitelyPresentable.{0} X] :
    IsFinitelyPresentable.{0} ((Functor.const B).obj X) := by
  let := Cardinal.fact_isRegular_aleph0.{0}
  have : ((evaluation B C).obj star).IsCardinalAccessible Cardinal.aleph0.{0} := by
    change ((evaluation B C).obj star).IsFinitelyAccessible.{0}
    rw [Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize]
    constructor
    intros
    infer_instance
  have : IsCardinalPresentable ((evaluationLeftAdjoint C star).obj X) Cardinal.aleph0.{0} :=
    (evaluationAdjunctionRight C star).isCardinalPresentable_leftAdjoint_obj Cardinal.aleph0.{0} X
  exact (average k X).isCardinalPresentable Cardinal.aleph0.{0}

variable [MonoidalCategory C] [MonoidalPreadditive C]

scoped instance preadditive : MonoidalPreadditive (B ⥤ C) where
  whiskerLeft_zero := by intros; ext x; simp
  zero_whiskerRight := by intros; ext x; simp
  whiskerLeft_add := by intros; ext x; simp
  add_whiskerRight := by intros; ext x; simp

scoped instance linear [MonoidalLinear k C] : MonoidalLinear k (B ⥤ C) where
  whiskerLeft_smul := by intros; ext x; simp
  smul_whiskerRight := by intros; ext x; simp

/-- Trivial involutions are preserved by the pointwise tensor product. -/
scoped instance constMonoidal : (Functor.const B : C ⥤ B ⥤ C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := fun X Y => NatIso.ofComponents (fun _ => Iso.refl (X ⊗ Y)) (by intros; simp)
    μIso_hom_natural_left := by intros; ext x; simp
    μIso_hom_natural_right := by intros; ext x; simp
    associativity := by intros; ext x; simp
    left_unitality := by intros; ext x; simp
    right_unitality := by intros; ext x; simp
  }

end Involutions
end CatLib
