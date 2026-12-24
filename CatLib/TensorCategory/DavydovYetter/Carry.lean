/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:25:04 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.SlidePair
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Coefficients on the scalar block in the Davydov–Yetter action

The pairing is any morphism of the relative center to the tensor unit.
This puts no fullness condition on the tensor functor.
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
variable {n m : ℕ} {P P' R R' Q B W : D}
  [MonoidalCategory C] [F.Monoidal] (V : RelativeCenter F)

local notation "I" => 𝟙_ D

/-- Regard the scalar cochain as an endomorphism of the product of the letters. -/
def scalarEnd (f : Family F n (I) (I) (I)) (w : Word C n) :
    product F n (I) w ⟶ product F n (I) w :=
  f w ≫ (ρ_ _).hom

/-- Move the coefficient past the last block, then apply its scalar cochain. -/
def carry (f : Family F n (I) (I) (I)) : Family F n V.1 (I) V.1 :=
  fun w => onWord F (λ_ V.1).inv w ≫ (slide V (I) w).hom ≫ scalarEnd f w ▷ V.1

variable {V} {U : RelativeCenter F} (e : V ⊗ U ⟶ 𝟙_ (RelativeCenter F))

theorem unitor_cap : (λ_ V.1).inv ▷ U.1 ≫ cap e (I) = e.f := by
  unfold cap
  monoidal

/-- Pairing the transported coefficient with its partner leaves exactly
the scalar cochain, with the pairing applied to the source. -/
theorem carry_pair (f : Family F n (I) (I) (I)) :
    post e.f (through U (carry V f)) = change e.f (𝟙 _) f := by
  funext w
  rw [change_source]
  apply (cancel_mono (ρ_ (product F n (I) w)).hom).mp
  unfold post through
  simp only [carry, comp_whiskerRight, assoc]
  change (slide U V.1 w).hom ≫ onWord F (λ_ V.1).inv w ▷ U.1 ≫
    (slide V (I) w).hom ▷ U.1 ≫ scalarEnd f w ▷ V.1 ▷ U.1 ≫ cap e _ = _
  rw [cap_natural, slide_natural_assoc, slide_cap_assoc, onWord_comp_assoc, unitor_cap]
  rfl

end CatLib.DavydovYetter.Bar
