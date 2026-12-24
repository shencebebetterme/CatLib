/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:07:06 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.FirstInput
public import CatLib.TensorCategory.DavydovYetter.Differential
public import CatLib.CategoryTheory.Homological.Bar.Normalized
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The multilinear normalization theorem

The comparison identifies the usual condition on unit inputs with
vanishing on the degeneracies of the bar resolution, on arbitrary
cochains.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory D]
  {F : C ⥤ D}

open Functor.LaxMonoidal Functor.OplaxMonoidal
variable [MonoidalCategory C] [F.Monoidal] [Preadditive D] [MonoidalPreadditive D]
  [LeftRigidCategory C] [RightRigidCategory D] (p : HopfDouble.Relative F)
  (n : ℕ) (A B : RelativeCenter F)
local notation "G" => comonad p

theorem read_eq_zero_iff (f : source p n A ⟶ B) :
    read p n A B f = 0 ↔ f = 0 := by
  have h : read p n A B 0 = 0 := by simpa only [sub_self] using read_sub p n A B 0 0
  exact ⟨fun e => read_injective p n A B (e.trans h.symm), by rintro rfl; exact h⟩

theorem unit_input_degeneracy (f : source p (n+1) A ⟶ B) :
    atHead (read p (n+1) A B f) (𝟙_ C) = 0 ↔
      (CatLib.Bar.power (G).toFunctor n).map ((G).δ.app A) ≫ f = 0 := by
  rw [← read_eq_zero_iff p n A B]
  let a := (ρ_ A.1).inv ≫ A.1 ◁ ε F
  let b := (λ_ (F.obj (𝟙_ C))).hom ≫ η F
  rw [read_succ, ← (change_injective a b).eq_iff, change_zero]
  change change ((ρ_ _).inv ≫ _ ◁ ε F) ((λ_ _).hom ≫ η F)
      (atHead (expandOne p A.1 _) (𝟙_ C)) = 0 ↔ _
  rw [expandOne_at_unit]
  exact iff_of_eq (congrArg (· = 0) (read_free p n B (A' := A) (A := (G).obj A) (p.unit A.1) f)).symm

/-- The comparison carries normalized bar cochains exactly to
multilinear cochains vanishing on words with a unit letter. -/
theorem read_unitInputs_iff (f : source p n A ⟶ B) :
    UnitInputs (read p n A B f) ↔ CatLib.Bar.Normalized (G) n (X := A) f := by
  induction n generalizing A with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [UnitInputs, CatLib.Bar.normalized_succ, unit_input_degeneracy, and_comm]
    exact and_congr ((unitInputs_spread_iff (p A.1) (moveUnit F)
      (read p n ((G).obj A) B f)).trans (ih _ _)) Iff.rfl

end CatLib.DavydovYetter.Bar
