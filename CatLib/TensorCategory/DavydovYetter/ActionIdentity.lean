/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:28:27 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Intertwining
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Detecting the order of the action at the identity cochain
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

theorem reindex_injective {m n : ℕ} (e : m = n) {P R Q : D} :
    Function.Injective (reindex (F := F) (P := P) (R := R) (Q := Q) e) := by
  subst n
  exact Function.injective_id

variable (k : Type*) [CommRing k] [MonoidalCategory C] [F.Monoidal]
  [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [RigidCategory C] [RigidCategory D]
  (p : HopfDouble.Relative F) (A B : RelativeCenter F)

variable (m n : ℕ)
local notation "J" => 𝟙_ (RelativeCenter F)

local notation "I" => 𝟙_ D

theorem signedConcat_one (f : Family F n B.1 (I) B.1) :
    signedConcat (cochainOne k p B).val f = reindex (Nat.zero_add n).symm f := by
  have he : (cochainOne k p B).val =
      (fun _ => 𝟙 B.1 ≫ (λ_ B.1).inv : Family F 0 B.1 (I) B.1) := by
    funext w
    erw [cochainOne_apply, id_comp]
  have hu : change (𝟙 B.1) (𝟙 _) f = f := by
    funext w
    rw [change_source, onWord_id, id_comp]
  rw [he, signedConcat, concat_unit, hu, mul_zero, pow_zero, one_smul]

/-- Testing the formula at the degree-zero identity already detects
the full intertwining obstruction on the scalar block. -/
theorem scalarAction_identity_iff (f : term k (J) (J) n) :
    (scalarAction k p B B 0 n f (cochainOne k p B)).val =
        signedConcat (cochainOne k p B).val (beforeCross B f.val) ↔
      ∀ w, (wordCross B w).hom ≫ scalarEnd f.val w ▷ B.1 =
        B.1 ◁ scalarEnd f.val w ≫ (wordCross B w).hom := by
  rw [scalarAction_apply, signedConcat_one, signedConcat_one,
    (reindex_injective (Nat.zero_add n).symm).eq_iff, carry_eq_iff]

end CatLib.DavydovYetter.Bar
