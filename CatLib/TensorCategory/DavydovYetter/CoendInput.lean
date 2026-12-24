/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:02:54 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.IteratedCoend
public import CatLib.TensorCategory.DavydovYetter.InnerFace
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The counit on coend variables
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category* C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}
variable [MonoidalCategory C] [F.Monoidal] [LeftRigidCategory C] [RightRigidCategory D]
  (p : HopfDouble.Relative F) (n : ℕ) (A : RelativeCenter F) {Q : D}
local notation "G" => comonad p
local notation "T" => CatLib.Bar.power (Comonad.toFunctor (comonad p))
local notation "Z" => fun n A => CategoryTheory.Functor.obj ((T) n) A

theorem expand_map {A A' : RelativeCenter F} (a : A' ⟶ A) (f : (Z n A).1 ⟶ Q) :
    expand p n A' ((((T) n).map a).f ≫ f) = change a.f (𝟙 _) (expand p n A f) := by
  induction n generalizing A A' with
  | zero =>
    funext w
    change (a.f ≫ f) ≫ (λ_ Q).inv = a.f ≫ (f ≫ (λ_ Q).inv) ≫ 𝟙 (𝟙_ D) ▷ Q
    rw [id_whiskerRight, comp_id, assoc]
  | succ n ih =>
    funext w
    let X := w.1
    have e := ih ((G).map a) f
    have h := congrArg (prepend (F.obj X) ((p A'.1).part.app X)
      ((moveUnit F).hom.app X)) e
    rw [prepend_change, whiskerLeft_id, id_comp] at h
    change prepend (F.obj X) _ _ _ =
      prepend (F.obj X) ((p A'.1).part.app X ≫ F.obj X ◁ p.map a.f) _ _ at h
    rw [p.natural] at h
    change _ = change (a.f ▷ F.obj X) (𝟙 (𝟙_ D) ▷ F.obj X)
      (atHead (expand p (n+1) A f) X) w.2
    rw [expand_head, change_prepend, id_whiskerRight, comp_id]
    exact congrFun h w.2

theorem expand_post {Q' : D} (f : (Z n A).1 ⟶ Q) (b : Q ⟶ Q') :
    expand p n A (f ≫ b) = post b (expand p n A f) := by
  induction n generalizing A with
  | zero =>
    funext w
    change (f ≫ b) ≫ (λ_ Q').inv = (f ≫ (λ_ Q).inv) ≫ (𝟙_ D) ◁ b
    rw [assoc, leftUnitor_inv_naturality, assoc]
  | succ n ih =>
    funext w
    have e := congrArg (prepend (F.obj w.1) ((p A.1).part.app w.1)
      ((moveUnit F).hom.app w.1)) (ih ((G).obj A) f)
    rw [prepend_post] at e
    exact congrFun e w.2

theorem expand_counit (f : (Z n A).1 ⟶ Q) (X : C) :
    atHead (expand p (n+1) A ((((T) n).map ((G).ε.app A)).f ≫ f)) X =
      prepend (F.obj X) (A.2.β X).hom ((ρ_ (F.obj X)).hom ≫ (λ_ (F.obj X)).inv)
        (expand p n A f) := by
  rw [expand_head, expand_map, prepend_change, whiskerLeft_id, id_comp]
  erw [p.counit_spec A X]
  rfl

variable [Preadditive D] [MonoidalPreadditive D]

theorem expand_sub (f g : (Z n A).1 ⟶ Q) :
    expand p n A (f-g) = expand p n A f - expand p n A g := by
  induction n generalizing A with
  | zero =>
    funext w
    exact Preadditive.sub_comp f g (λ_ Q).inv
  | succ n ih =>
    funext w
    have e := congrArg (prepend (F.obj w.1) ((p A.1).part.app w.1)
      ((moveUnit F).hom.app w.1)) (ih ((G).obj A) f g)
    rw [prepend_sub] at e
    exact congrFun e w.2

end CatLib.DavydovYetter.Bar
