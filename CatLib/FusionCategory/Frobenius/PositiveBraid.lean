/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:57:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Incoming

/-! # Sliding a block and sliding its two factors -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory BraidedCategory BraidPadding ArtinBraid FusionCenter Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) {T : C}

variable {X Y Z D E : C} {U V W : Word C}

theorem slide_pair (X Y Z D : C) :
    (α_ X Y Z).hom ▷ D ≫ slide X (Y ⊗ Z) D ≫ slide Y Z (X ⊗ D) =
    (β_ Y X).inv ▷ Z ▷ D ≫ slide (Y ⊗ X) Z D ≫ Z ◁ (α_ Y X D).hom := by
  unfold slide
  rw [braiding_tensor_left_inv,braiding_tensor_right_inv Z Y X]
  monoidal

namespace Operator
variable {r} (A B : Word C)

theorem output_pair (P : Family r Z) (f : U.obj ⟶ ((A.obj ⊗ B.obj) ⊗ Z) ⊗ V.obj) :
    (((output r A).pair (output r B)).act P).holds U V f ↔
    ((output r (B.pair A)).act P).holds U V (f ≫ (β_ B.obj A.obj).inv ▷ Z ▷ V.obj) := by
  let g := (f ≫ (β_ B.obj A.obj).inv ▷ Z ▷ V.obj) ≫ slide (B.obj ⊗ A.obj) Z V.obj
  change P.holds U (B.pair (A.pair V)) (((f ≫ (α_ _ _ _).hom ▷ V.obj) ≫
    slide A.obj (B.obj ⊗ Z) V.obj) ≫ slide B.obj Z (A.obj ⊗ V.obj)) ↔
    P.holds U ((B.pair A).pair V) g
  have eq : ((f ≫ (α_ _ _ _).hom ▷ V.obj) ≫ slide A.obj (B.obj ⊗ Z) V.obj) ≫
      slide B.obj Z (A.obj ⊗ V.obj) = g ≫ Z ◁ (α_ B.obj A.obj V.obj).hom := by
    simp only [g,Category.assoc,slide_pair]
  rw [eq]
  constructor
  · intro h
    have ht := P.post h (Framed.assoc r B A V).symm
    rwa [Iso.symm_hom,Category.assoc,← whiskerLeft_comp,Iso.hom_inv_id,whiskerLeft_id,
      Category.comp_id] at ht
  · exact fun h => P.post h (Framed.assoc r B A V)

theorem output_cross :
    Good ((output r A).pair (output r B)) (output r (B.pair A)) (β_ B.obj A.obj).inv ∧
    Good (output r (B.pair A)) ((output r A).pair (output r B)) (β_ B.obj A.obj).hom := by
  constructor
  · intro Z P U V f hf
    exact (output_pair A B P f).mp hf
  · intro Z P U V f hf
    apply (output_pair A B P _).mpr
    rwa [Category.assoc,← comp_whiskerRight,← comp_whiskerRight,Iso.hom_inv_id,
      id_whiskerRight,id_whiskerRight,Category.comp_id]

theorem output_eq :
    Good ((output r A).pair (output r B)) (output r (A.pair B)) (𝟙 _) ∧
    Good (output r (A.pair B)) ((output r A).pair (output r B)) (𝟙 _) := by
  have hd := output_cross (r := r) A B
  constructor
  · simpa only [Iso.inv_hom_id] using hd.1.comp (output_good (Framed.braid r B A))
  · simpa only [Iso.symm_hom,Iso.inv_hom_id] using
      (output_good (Framed.braid r B A).symm).comp hd.2

theorem positive_braid (r : RibbonStructure C) (X Y : C) :
    Good ((positive r X).pair (positive r Y)) ((positive r Y).pair (positive r X)) (β_ X Y).hom ∧
    Good ((positive r Y).pair (positive r X)) ((positive r X).pair (positive r Y)) (β_ X Y).inv := by
  have h := output_eq (r := r) (.atom X) (.atom Y)
  have l := output_cross (r := r) (.atom Y) (.atom X)
  exact ⟨by simpa only [Category.id_comp] using h.1.comp l.2,
    by simpa only [Category.comp_id] using l.1.comp h.2⟩

end Operator

end CatLib.Frobenius.Alexander
