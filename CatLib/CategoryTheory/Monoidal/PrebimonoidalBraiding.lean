/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 00:51:48 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Prebimonoidal
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Prebimonoidality detects braidedness for strong monoidal functors -/

@[expose] public section
namespace CatLib.Prebimonoidal
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]

theorem middle_injective {A Y B X B' X' : C} (a : 𝟙_ C ≅ A) (b : 𝟙_ C ≅ Y)
    {y z : B ⊗ X ⟶ X' ⊗ B'} (h : middle A Y y = middle A Y z) : y = z := by
  unfold middle at h
  simp only [cancel_epi,cancel_mono] at h
  have hw : y ▷ Y = z ▷ Y := by
    apply (cancel_mono (λ_ _).inv).mp
    apply (cancel_mono (a.hom ▷ _)).mp
    rw [Category.assoc,Category.assoc,leftUnitor_inv_naturality_assoc,
      leftUnitor_inv_naturality_assoc,whisker_exchange,whisker_exchange _ (z ▷ Y),h]
  apply (cancel_mono (ρ_ _).inv).mp
  apply (cancel_mono (_ ◁ b.hom)).mp
  rw [Category.assoc,Category.assoc,rightUnitor_inv_naturality_assoc,
    rightUnitor_inv_naturality_assoc,← whisker_exchange,← whisker_exchange z,hw]

variable [BraidedCategory C] [BraidedCategory D]

def PreservesMiddle (F : C ⥤ D) [F.LaxMonoidal] [F.OplaxMonoidal] : Prop :=
  ∀ A B X Y : C, Compatible A Y F (β_ B X).hom (β_ (F.obj B) (F.obj X)).hom

/-- Proposition 3.11 for the given strong monoidal structure. -/
theorem preservesMiddle_iff (F : C ⥤ D) [F.Monoidal] :
    PreservesMiddle F ↔ ∀ B X : C, μ F B X ≫ F.map (β_ B X).hom =
      (β_ (F.obj B) (F.obj X)).hom ≫ μ F X B := by
  constructor
  · intro h B X
    have eq := (compatible_conjugate (𝟙_ C) (𝟙_ C) F (β_ B X).hom).trans
      (h (𝟙_ C) B X (𝟙_ C)).symm
    simp only [cancel_epi,cancel_mono] at eq
    have e := middle_injective (Functor.Monoidal.εIso F) (Functor.Monoidal.εIso F) eq
    rw [← e,conjugate,Category.assoc,Category.assoc,Functor.Monoidal.δ_μ,Category.comp_id]
  intro h A B X Y
  have eq := compatible_conjugate A Y F (β_ B X).hom
  have t : conjugate F (β_ B X).hom = (β_ (F.obj B) (F.obj X)).hom := by
    rw [conjugate,← Category.assoc,h,Category.assoc,Functor.Monoidal.μ_δ,Category.comp_id]
  rwa [t] at eq

theorem preservesMiddle (F : C ⥤ D) [F.Braided] : PreservesMiddle F :=
  (preservesMiddle_iff F).mpr (Functor.Braided.braided (F := F))

@[instance_reducible]
def braidedOfPreservesMiddle (F : C ⥤ D) [F.Monoidal] (h : PreservesMiddle F) :
    F.Braided where
  braided := (preservesMiddle_iff F).mp h

end CatLib.Prebimonoidal
