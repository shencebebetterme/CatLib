/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:41:08 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativePairPresentation
public import CatLib.CategoryTheory.Monoidal.UnitSections
public import CatLib.CategoryTheory.Monoidal.PairSections

/-! # Recovering the two factors of a monoidal presentation

A presentation of the ordered pair gives monoidal comparisons on both
unit sections. Their mixed tensorators recover the prescribed interchange.
-/

@[expose] public section
noncomputable section
namespace CatLib.PairInterchange.Presentation
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C D P : Type*} [Category* C] [Category* D] [Category* P]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory P]
    {L : C ⥤ P} {R : D ⥤ P} [L.Monoidal] [R.Monoidal]
    {F : C × D ⥤ P} [F.Monoidal] {s : PairInterchange L R}
    (p : s.Presentation F)

/-- Identify the action of the left factor with its restriction along the left section. -/
def leftIso : L ≅ Prod.sectL C (𝟙_ D) ⋙ F :=
  NatIso.ofComponents (fun X => leftInc R (L.obj X) ≪≫ (p.iso (X,𝟙_ D)).symm)
    fun {X Y} f => by
      apply (cancel_mono (p.iso (Y,𝟙_ D)).hom).mp
      dsimp only [Prod.sectL, Iso.trans_hom, Iso.symm_hom, Functor.comp_map]
      rw [assoc, assoc, Iso.inv_hom_id, comp_id, assoc, p.naturality, assoc, Iso.inv_hom_id_assoc]
      simp [leftInc, id_tensorHom, ← whisker_exchange]

/-- The analogous comparison on the right section. -/
def rightIso : R ≅ Prod.sectR (𝟙_ C) D ⋙ F :=
  NatIso.ofComponents (fun Y => rightInc L (R.obj Y) ≪≫ (p.iso (𝟙_ C,Y)).symm)
    fun {X Y} f => by
      apply (cancel_mono (p.iso (𝟙_ C,Y)).hom).mp
      dsimp only [Prod.sectR, Iso.trans_hom, Iso.symm_hom, Functor.comp_map]
      rw [assoc, assoc, Iso.inv_hom_id, comp_id, assoc, p.naturality, assoc, Iso.inv_hom_id_assoc]
      simp [rightInc, tensorHom_id, whisker_exchange]

/-- Tensor comparison with the output written in the presentation. -/
theorem join_map {U V W : C × D} (f : U ⊗ V ⟶ W)
    {X Y : P} (a : X ⟶ (R.obj U.2 ⊗ L.obj U.1)) (b : Y ⟶ (R.obj V.2 ⊗ L.obj V.1)) :
    ((a ≫ (p.iso U).inv) ⊗ₘ (b ≫ (p.iso V).inv)) ≫ μ F U V ≫ F.map f ≫ (p.iso W).hom =
      (a ⊗ₘ b) ≫ s.join U V ≫ (R.map f.2 ⊗ₘ L.map f.1) := by
  rw [p.naturality, ← assoc (μ F _ _), p.tensor, assoc, ← assoc,
    tensorHom_comp_tensorHom, assoc, assoc b, Iso.inv_hom_id, Iso.inv_hom_id, comp_id, comp_id]

instance leftIso_isMonoidal : p.leftIso.hom.IsMonoidal := by
  apply isMonoidal_of_tensor
  intro X Y
  apply (cancel_mono (p.iso (X ⊗ Y,𝟙_ D)).hom).mp
  change (μ L X Y ≫ (leftInc R (L.obj (X ⊗ Y))).hom ≫ (p.iso (X ⊗ Y,𝟙_ D)).inv) ≫ _ =
    _
  simp only [comp_μ, assoc, Iso.inv_hom_id, comp_id]
  exact ((p.join_map (U := (X,𝟙_ D)) (V := (Y,𝟙_ D))
    (𝟙 _ ×ₘ (λ_ (𝟙_ D)).hom) (leftInc R (L.obj X)).hom
    (leftInc R (L.obj Y)).hom).trans (s.left_join X Y)).symm

instance rightIso_isMonoidal : p.rightIso.hom.IsMonoidal := by
  apply isMonoidal_of_tensor
  intro X Y
  apply (cancel_mono (p.iso (𝟙_ C,X ⊗ Y)).hom).mp
  change (μ R X Y ≫ (rightInc L (R.obj (X ⊗ Y))).hom ≫ (p.iso (𝟙_ C,X ⊗ Y)).inv) ≫ _ =
    _
  simp only [comp_μ, assoc, Iso.inv_hom_id, comp_id]
  exact ((p.join_map (U := (𝟙_ C,X)) (V := (𝟙_ C,Y))
    ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 _) (rightInc L (R.obj X)).hom
    (rightInc L (R.obj Y)).hom).trans (s.right_join X Y)).symm

theorem ordered (X : C) (Y : D) :
    (p.rightIso.hom.app Y ⊗ₘ p.leftIso.hom.app X) ≫ μ F (𝟙_ C,Y) (X,𝟙_ D) ≫
      F.map ((λ_ X).hom ×ₘ (ρ_ Y).hom) = (p.iso (X,Y)).inv := by
  apply (cancel_mono (p.iso (X,Y)).hom).mp
  rw [assoc, assoc, Iso.inv_hom_id]
  exact (p.join_map (U := (𝟙_ C,Y)) (V := (X,𝟙_ D))
    ((λ_ X).hom ×ₘ (ρ_ Y).hom) (rightInc L (R.obj Y)).hom
    (leftInc R (L.obj X)).hom).trans (s.ordered_join X Y)

theorem reversed (X : C) (Y : D) :
    (p.leftIso.hom.app X ⊗ₘ p.rightIso.hom.app Y) ≫ μ F (X,𝟙_ D) (𝟙_ C,Y) ≫
      F.map ((ρ_ X).hom ×ₘ (λ_ Y).hom) = (s.swap X Y).hom ≫ (p.iso (X,Y)).inv := by
  apply (cancel_mono (p.iso (X,Y)).hom).mp
  rw [assoc, assoc, assoc, Iso.inv_hom_id, comp_id]
  exact (p.join_map (U := (X,𝟙_ D)) (V := (𝟙_ C,Y))
    ((ρ_ X).hom ×ₘ (λ_ Y).hom) (leftInc R (L.obj X)).hom
    (rightInc L (R.obj Y)).hom).trans (s.reversed_join X Y)

end CatLib.PairInterchange.Presentation
