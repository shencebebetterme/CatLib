/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:57:42 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.SeparateMates
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Free
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The central monad on dinatural components

GHS (3.19), (3.20), (3.23) and (3.24). Keep the tensorators, including
the change of right dual on the two inputs to multiplication.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
namespace Inputs

variable {C : Type u} {D : Type*} [Category.{v} C] [Category.{w} D] [MonoidalCategory D]
  {F : C ⥤ D} {n : ℕ} {P P' R R' Q : D}
variable [MonoidalCategory C] [F.Monoidal] (p : HopfDouble.Relative F)
open HopfDouble.Relative Functor.OplaxMonoidal

variable [RightRigidCategory D]

/-- The original one-variable coend inclusion, with no leading unit on `F.obj X`. -/
def injection (V : D) (X : C) : (F.obj X)ᘁ ⊗ (V ⊗ F.obj X) ⟶ (p V).obj :=
  (tensorLeftHomEquiv _ (F.obj X) _ _).symm ((p V).part.app X)

omit [MonoidalCategory C] [F.Monoidal] in
theorem injection_mate (V : D) (X : C) :
    tensorLeftHomEquiv _ (F.obj X) _ _ (injection p V X) = (p V).part.app X :=
  Equiv.apply_symm_apply _ _

@[reassoc]
theorem injection_action (A : RelativeCenter F) (X : C) :
    injection p A.1 X ≫ p.counit A =
      (tensorLeftHomEquiv _ (F.obj X) _ _).symm (A.2.β X).hom := by
  rw [injection, ← mate_post, p.counit_spec]

theorem crossing_injection (A : RelativeCenter F) (X : C) :
    (A.2.β X).hom =
      tensorLeftHomEquiv _ (F.obj X) _ _ (injection p A.1 X) ≫ F.obj X ◁ p.counit A := by
  rw [injection_mate, p.counit_spec]

variable [LeftRigidCategory C]
local notation "T" => Adjunction.toMonad (HopfDouble.Relative.adjunction p)

theorem unit_formula (V : D) :
    (T).η.app V =
      (ρ_ V).inv ≫ V ◁ Functor.LaxMonoidal.ε F ≫
        tensorLeftHomEquiv _ (F.obj (𝟙_ C)) _ _ (injection p V (𝟙_ C)) ≫
        η F ▷ (p V).obj ≫ (λ_ _).hom := by
  rw [injection_mate]
  rfl

theorem multiplication_formula (V : D) (X Y : C) :
    separate (F.obj X) (F.obj Y) ((V ⊗ F.obj X) ⊗ F.obj Y) ≫
        (F.obj Y)ᘁ ◁ ((α_ (F.obj X)ᘁ (V ⊗ F.obj X) (F.obj Y)).inv ≫
          injection p V X ▷ F.obj Y) ≫
        injection p (p V).obj Y ≫ (T).μ.app V =
      (δ F X Y)ᘁ ▷ _ ≫ (F.obj (X ⊗ Y))ᘁ ◁ r F V X Y ≫ injection p V (X ⊗ Y) := by
  have e : injection p (p V).obj Y ≫ (T).μ.app V =
      (tensorLeftHomEquiv _ (F.obj Y) _ _).symm (p.crossing V Y) :=
    injection_action p (p.free.obj V) Y
  rw [e, injection, injection, ← tensorLeftHomEquiv_symm_naturality, HopfDouble.slide, assoc]
  refine (last_mate ((p V).part.app X) (p.crossing V Y)).symm.trans ?_
  rw [p.cross_assoc]
  simp only [l, assoc, Iso.hom_inv_id, comp_id]
  rfl

end Inputs
end CatLib.DavydovYetter.Bar
