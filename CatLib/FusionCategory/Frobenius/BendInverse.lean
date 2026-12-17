/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:09:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BendComposition

/-! # The inverse pairing as a pair of nested cups

Plugging the second row into the inner cup leaves the column
corresponding to that row's underlying morphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Contraction
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] {k : Type} [Field k] [FusionCategory k C]
    [BraidedCategory C]
open scoped MonoidalCategory
variable (p : PivotalStructure C) {R : ExtraArrows C} {w : AbsoluteValue k ℝ≥0}
    (A B D E : Shape C)

section
variable {X Y : C}
omit [BraidedCategory C]

theorem pivotal_snake (X : C) :
    (bidualCup (p.iso.app X)) ▷ (Xᘁ : C) ≫ (α_ _ _ _).hom ≫
      (Xᘁ : C) ◁ pivotalCap p X = (λ_ _).hom ≫ (ρ_ _).inv := by
  rw [bidualCup,comp_whiskerRight,Category.assoc,associator_naturality_middle_assoc]
  dsimp only [Functor.id_obj]
  rw [← whiskerLeft_comp,pivotalCap,← comp_whiskerRight_assoc,Iso.app_inv,
    p.iso.inv_hom_id_app]
  erw [id_whiskerRight,Category.id_comp]
  exact ExactPairing.evaluation_coevaluation _ _

theorem recover_mate (f : X ⟶ Y) :
    (λ_ (Yᘁ : C)).inv ≫ (bidualCup (p.iso.app X)) ▷ (Yᘁ : C) ≫ (α_ _ _ _).hom ≫
      (Xᘁ : C) ◁ bentRow p f ≫ (ρ_ _).hom = fᘁ := by
  have he : bentRow p f = X ◁ fᘁ ≫ pivotalCap p X := (pivotalCap_dinatural p f).symm
  dsimp only [Functor.id_obj]
  rw [he,whiskerLeft_comp,Category.assoc,← associator_naturality_right_assoc,
    ← whisker_exchange_assoc,← leftUnitor_inv_naturality_assoc]
  slice_lhs 3 5 => erw [pivotal_snake p X]
  simp

def inverseCup (X Y : C) :
    𝟙_ C ⟶ (Y ⊗ (Xᘁ : C)) ⊗ (X ⊗ (Yᘁ : C)) :=
  η_ Y (Yᘁ) ≫ Y ◁ (λ_ (Yᘁ : C)).inv ≫
    Y ◁ ((bidualCup (p.iso.app X)) ▷ (Yᘁ : C)) ≫
    Y ◁ (α_ (Xᘁ : C) X (Yᘁ : C)).hom ≫ (α_ _ _ _).inv

theorem inverseCup_row (f : X ⟶ Y) :
    inverseCup p X Y ≫ (Y ⊗ (Xᘁ : C)) ◁ bentRow p f ≫ (ρ_ _).hom = bent f := by
  rw [inverseCup]
  calc
    _ = η_ Y (Yᘁ) ≫ Y ◁ ((λ_ (Yᘁ : C)).inv ≫
        (bidualCup (p.iso.app X)) ▷ (Yᘁ : C) ≫ (α_ _ _ _).hom ≫
        (Xᘁ : C) ◁ bentRow p f ≫ (ρ_ _).hom) := by monoidal
    _ = _ := by rw [recover_mate,coevaluation_comp_rightAdjointMate]; rfl

theorem inverseCup_test (f : X ⟶ Y) (g : Y ⟶ X) :
    inverseCup p X Y ≫ (bentRow p g ⊗ₘ bentRow p f) ≫ (λ_ (𝟙_ C)).hom =
      comparisonTrace k p.iso X (f ≫ g) • 𝟙 (𝟙_ C) := by
  rw [tensorHom_def',Category.assoc,unitors_equal,rightUnitor_naturality,
    ← Category.assoc _ _ (bentRow p g),← Category.assoc _ _ (bentRow p g),inverseCup_row,bent_comp_row k]

end

theorem Expansion.inverseCup :
    Expansion p R w .one (.prod (A.hom B) (B.hom A)) (Contraction.inverseCup p A.eval B.eval) :=
  (pure (.cup B)).comp ((left B (move (.symm (.left B.dual)))).comp
    ((left B ((pure (.turn A)).right B.dual)).comp
      ((left B (move (.assoc A.dual A B.dual))).comp
        (move (.symm (.assoc B A.dual (B.hom A)))))))

end CatLib.Frobenius.Contraction
