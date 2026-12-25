/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:44:47 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.CoendPower
public import CatLib.TensorCategory.DavydovYetter.Complex
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Removing the first letter under the free adjunction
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
variable [MonoidalCategory C] [F.Monoidal] [LeftRigidCategory C] [RightRigidCategory D]
  (p : HopfDouble.Relative F)
local notation "T" => Adjunction.toMonad (HopfDouble.Relative.adjunction p)
local notation "Z" => CatLib.MonadBar.term (T)
local notation "a₀" => HopfDouble.Relative.adjunction p
local notation "G" => Comonad.toFunctor (comonad p)
local notation "U" => RelativeCenter.forget F
local notation "L" => HopfDouble.Relative.free p
local notation "r" => CatLib.Bar.reducedTerm (a₀)
local notation "s" => CatLib.Bar.reducedFree (a₀)

variable (A : RelativeCenter F) (n : ℕ)

@[reassoc] theorem reducedTerm_inside :
    (inside p A.1 n).hom ≫ (r A (n+1)).hom = (r ((G).obj A) n).hom := by
  induction n with
  | zero =>
    rw [CatLib.Bar.reducedTerm_succ, CatLib.Bar.reducedFree_hom]
    change 𝟙 _ ≫ (U).map ((L).map (𝟙 A.1) ≫ 𝟙 _) = 𝟙 _
    rw [id_comp, comp_id, (L).map_id, (U).map_id]
  | succ n ih =>
    rw [CatLib.Bar.reducedTerm_succ, CatLib.Bar.reducedTerm_succ,
      CatLib.Bar.reducedFree_hom, CatLib.Bar.reducedFree_hom]
    change (U).map ((L).map (inside p A.1 n).hom) ≫ (U).map _ = (U).map _
    rw [← (U).map_comp, ← assoc, ← (L).map_comp, ih]
    rfl

@[reassoc] theorem reducedFree_inside :
    (L).map (inside p A.1 n).hom ≫ (s A (n+1)).hom = (s ((G).obj A) n).hom := by
  rw [CatLib.Bar.reducedFree_hom, CatLib.Bar.reducedFree_hom,
    ← assoc, ← (L).map_comp, reducedTerm_inside]
  rfl

variable [Preadditive D] [MonoidalPreadditive D] (k : Type*) [CommRing k]
  [Linear k D] [MonoidalLinear k D] (B : RelativeCenter F)
local notation "red" => CatLib.Bar.reduceCochain (a₀) k

theorem reduceCochain_inside (f : source p (n+1) A ⟶ B) :
    (inside p A.1 n).hom ≫ red A B (n+1) f = red ((G).obj A) B n f := by
  rw [CatLib.Bar.reduceCochain_apply, CatLib.Bar.reduceCochain_apply]
  refine Eq.trans ((a₀).homEquiv_naturality_left (inside p A.1 n).hom
    ((s A (n+1)).hom ≫ f)).symm ?_
  rw [reducedFree_inside_assoc]
  rfl

theorem evaluate_reduceCochain (f : source p n A ⟶ B) :
    evaluate p n A.1 (red A B n f) = read p n A B f := by
  induction n generalizing A with
  | zero =>
    funext x
    rw [read_zero, evaluate, CatLib.Bar.reduceCochain_apply, CatLib.Bar.reducedFree_hom]
    change (a₀).homEquiv A.1 B (((L).map (𝟙 A.1) ≫ 𝟙 _) ≫ f) ≫ (λ_ B.1).inv = _
    rw [(L).map_id, comp_id, id_comp, Adjunction.homEquiv_unit, assoc]
    rfl
  | succ n ih =>
    rw [evaluate, reduceCochain_inside, read_succ]
    exact congrArg (expandOne p A.1) (ih ((G).obj A) f)

end Inputs
end CatLib.DavydovYetter.Bar
