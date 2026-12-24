/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:52:50 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Cocycles
public import CatLib.FusionCategory.Deformation.FunctorCochains
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # One-cochains with trivial coefficients

Remove the extra unit factors in the multilinear complex to obtain
endomorphisms of the functor.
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
  (k : Type*) [CommRing k] [Linear k D] [MonoidalLinear k D]

local notation "J" => 𝟙_ (RelativeCenter F)

def naturalOne : (F ⟶ F) →ₗ[k] term k (J) (J) 1 where
  toFun a := ⟨fun w => ((𝟙_ D) ◁ a.app w.1) ≫ (ρ_ _).inv, by
    refine ⟨fun _ => True.intro, ?_⟩
    intro X Y f
    funext w
    change (𝟙_ D) ◁ F.map f ≫ ((𝟙_ D) ◁ a.app Y ≫ (ρ_ _).inv) ≫ (𝟙 _) ▷ _ =
      𝟙 _ ≫ ((𝟙_ D) ◁ a.app X ≫ (ρ_ _).inv) ≫ ((𝟙_ D) ◁ F.map f) ▷ _
    rw [id_comp, id_whiskerRight, comp_id, assoc, ← rightUnitor_inv_naturality,
      ← assoc, ← whiskerLeft_comp, a.naturality, whiskerLeft_comp, assoc]⟩
  map_add' a b := by
    apply Subtype.ext
    funext w
    change (𝟙_ D) ◁ (a.app w.1 + b.app w.1) ≫ (ρ_ _).inv =
      (𝟙_ D) ◁ a.app w.1 ≫ (ρ_ _).inv + (𝟙_ D) ◁ b.app w.1 ≫ (ρ_ _).inv
    simp [Preadditive.add_comp]
  map_smul' r a := by
    apply Subtype.ext
    funext w
    change (𝟙_ D) ◁ (r • a.app w.1) ≫ (ρ_ _).inv =
      r • ((𝟙_ D) ◁ a.app w.1 ≫ (ρ_ _).inv)
    simp

theorem naturalOne_bijective : Function.Bijective (naturalOne k (F := F)) := by
  constructor
  · intro a b h
    ext X
    have e := congrFun (congrArg Subtype.val h) (X, PUnit.unit)
    change (𝟙_ D) ◁ a.app X ≫ (ρ_ _).inv = (𝟙_ D) ◁ b.app X ≫ (ρ_ _).inv at e
    have e' := congrArg (· ≫ (λ_ (F.obj X)).hom) ((cancel_mono _).mp e)
    rwa [leftUnitor_naturality, leftUnitor_naturality, cancel_epi] at e'
  · intro t
    let a : F ⟶ F :=
      { app := fun X => (λ_ _).inv ≫ t.val (X, PUnit.unit) ≫ (ρ_ _).hom ≫ (λ_ _).hom
        naturality := by
          intro X Y f
          have ht := congrFun ((show Natural t.val from t.property).2 f) PUnit.unit
          change (𝟙_ D) ◁ F.map f ≫ t.val (Y, PUnit.unit) ≫ (𝟙 _) ▷ _ =
            𝟙 _ ≫ t.val (X, PUnit.unit) ≫ ((𝟙_ D) ◁ F.map f) ▷ _ at ht
          rw [id_comp, id_whiskerRight, comp_id] at ht
          erw [leftUnitor_inv_naturality_assoc, ← assoc ((𝟙_ D) ◁ F.map f), ht,
            assoc, rightUnitor_naturality_assoc, leftUnitor_naturality, assoc, assoc, assoc]
          rfl }
    refine ⟨a, Subtype.ext ?_⟩
    funext w
    change (𝟙_ D) ◁ a.app w.1 ≫ (ρ_ _).inv = t.val w
    rw [← cancel_mono (ρ_ _).hom, assoc, Iso.inv_hom_id, comp_id,
      ← cancel_mono (λ_ _).hom, leftUnitor_naturality]
    cases w with
    | mk X u =>
      cases u
      dsimp [a]
      monoidal

end CatLib.DavydovYetter.Bar
