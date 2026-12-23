/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:09:38 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Restriction

/-! # The right module interpretation of crossings -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000


namespace Braided

open Centralizer Bimonad
variable {T : Monad C} [BraidedCategory C]
variable [IsBimonad T] [RightRigidCategory C] (P : Centralizer T.toFunctor)
local notation "H" => Universal.obj (P (𝟙_ C))
open scoped MonObj ComonObj HopfObj
attribute [local instance] coendBialgebra

def compareAction : Comparison P.oplaxMonad (RightAlgebra.action H).T where
  i := (rightRepresentation P).i
  tensor X Y := by
    rw [RightAlgebra.action_tensor]
    have h := (rightRepresentation P).tensor X Y
    rw [right_delta] at h
    exact h
  one := (rightRepresentation P).one

def modules : (RightAlgebra.action H).T.Algebra ⥤ Object T.toFunctor :=
  (compareAction P).restrict ⋙ P.toCenter

instance modules_iso : (modules P).IsIso := by unfold modules; infer_instance

instance modules_monoidal : (modules P).Monoidal := by unfold modules; infer_instance

theorem modules_strict : StrictMonoidal (modules P) :=
  (compareAction P).strict.comp (Centralizer.strict P)

theorem modules_over : modules P ⋙ Object.forget T.toFunctor =
    (RightAlgebra.action H).T.forget := rfl

theorem modules_formula (M : (RightAlgebra.action H).T.Algebra) (Y : C) :
    ((modules P).obj M).p.app Y = M.A ◁ (atUnit P).part.app Y ≫
      (α_ M.A (T.obj Y) H).inv ≫ (β_ M.A (T.obj Y)).hom ▷ H ≫
      (α_ (T.obj Y) M.A H).hom ≫ T.obj Y ◁ M.a := by
  change (P M.A).part.app Y ≫ T.obj Y ◁ ((rightRepresentation P).i.hom.app M.A ≫ M.a) = _
  rw [whiskerLeft_comp,← assoc,right_formula,assoc,assoc,assoc]

section
variable (p : Universal (𝟭 C) (𝟭 C)) (A : C) [BimonObj A]

def centralizer : Centralizer (RightAlgebra.action A).T.toFunctor := tensorCentralizer p A

def centralizerObject :
    (centralizer p A (𝟙_ C)).obj ≅ Aᘁ ⊗ p.obj := λ_ (Aᘁ ⊗ p.obj)

theorem centralizer_coaction (Y : C) :
    (atUnit (centralizer p A)).part.app Y ≫ (Y ⊗ A) ◁ (centralizerObject p A).hom =
      (tensorCoend p A).part.app Y := by
  change ((λ_ Y).inv ≫ (tensorCentralizer p A (𝟙_ C)).part.app Y) ≫
      (Y ⊗ A) ◁ (λ_ _).hom = _
  rw [tensor_family,braiding_tensorUnit_left]
  monoidal

end

section
variable (p : Universal (𝟭 C) (𝟭 C)) (A : C) [HopfObj A] [IsIso 𝒮[A]]
    [LeftRigidCategory C]

theorem tensor_hopf :
    ∃ k : HopfObj (centralizer p A (𝟙_ C)).obj, IsIso 𝒮[(centralizer p A (𝟙_ C)).obj] ∧
      k.toBimonObj = coendBialgebra (centralizer p A) :=
  coend_hopf (centralizer p A) (RightAlgebra.fusion A).1 (RightAlgebra.fusion A).2

end

end Braided
end CatLib.HopfDouble
