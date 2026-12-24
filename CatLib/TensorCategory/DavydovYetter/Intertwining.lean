/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:28:11 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.CrossingImage
public import CatLib.TensorCategory.DavydovYetter.ScalarFormula
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # When the component order in FGS Proposition 4.15 holds

Naturality of a relative half-braiding is tested on image morphisms.
Fullness suffices to interchange the two maps, as in the case of an
identity functor. The pointwise criterion needs no fullness assumption.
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

/-- The order of the two maps in the printed formula of Proposition 4.15. -/
def beforeCross (f : Family F n (I) (I) (I)) : Family F n V.1 (I) V.1 :=
  fun w => (place (F := F) V.1 w).hom ≫ V.1 ◁ scalarEnd f w ≫ (wordCross V w).hom

/-- The precise condition on the scalar cochain and the coefficient. -/
theorem carry_eq_iff (f : Family F n (I) (I) (I)) :
    carry V f = beforeCross V f ↔
      ∀ w, (wordCross V w).hom ≫ scalarEnd f w ▷ V.1 =
        V.1 ◁ scalarEnd f w ≫ (wordCross V w).hom := by
  rw [funext_iff]
  exact forall_congr' fun w => by rw [carry_apply, beforeCross, cancel_epi]

theorem wordCross_intertwines [F.Full] (w : Word C n)
    (t : product F n (I) w ⟶ product F n (I) w) :
    (wordCross V w).hom ≫ t ▷ V.1 = V.1 ◁ t ≫ (wordCross V w).hom := by
  obtain ⟨X, i, h⟩ := wordCross_image V w
  obtain ⟨f, hf⟩ := F.map_surjective (i.hom ≫ t ≫ i.inv)
  have e : F.map f ≫ i.hom = i.hom ≫ t := by rw [hf, assoc, assoc, Iso.inv_hom_id, comp_id]
  apply (cancel_epi (V.1 ◁ i.hom)).mp
  rw [← assoc, h, assoc, ← comp_whiskerRight, ← e, comp_whiskerRight,
    ← assoc, ← V.2.naturality, assoc, ← h, ← whiskerLeft_comp_assoc, e, whiskerLeft_comp, assoc]

theorem carry_eq_of_full [F.Full] (f : Family F n (I) (I) (I)) :
    carry V f = beforeCross V f :=
  (carry_eq_iff V f).mpr fun w => wordCross_intertwines V w _

variable (k : Type*) [CommRing k]
  [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [RigidCategory C] [RigidCategory D]
  (p : HopfDouble.Relative F) (A B : RelativeCenter F)

local notation "J" => 𝟙_ (RelativeCenter F)

/-- In particular the printed formula holds for full tensor functors. -/
theorem scalarAction_of_full [F.Full] (f : term k (J) (J) n) (g : term k A B m) :
    (scalarAction k p A B m n f g).val = signedConcat g.val (beforeCross B f.val) := by
  rw [scalarAction_apply, carry_eq_of_full]

end CatLib.DavydovYetter.Bar
