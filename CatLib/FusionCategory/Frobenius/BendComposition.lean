/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:07:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.EdgeResolution

/-! # Composition and trace of two open Hom strands -/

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
variable {p : PivotalStructure C} {R : ExtraArrows C} {w : AbsoluteValue k ℝ≥0}
    (A B D E : Shape C)

abbrev Shape.hom (X Y : Shape C) := Y.prod X.dual

namespace Expansion

theorem bend {f} (h : Expansion p R w A B f) :
    Expansion p R w .one (A.hom B) (bent f) :=
  (pure (.cup A)).comp (h.right A.dual)

theorem row {g} (h : Expansion p R w B A g) :
    Expansion p R w (A.hom B) .one (bentRow p g) :=
  (h.right A.dual).comp (pure (.close A))

end Expansion

section
variable {X Y Z : C}

def applyHom (Y Z : C) : (Z ⊗ (Yᘁ : C)) ⊗ Y ⟶ Z :=
  (α_ Z (Yᘁ : C) Y).hom ≫ Z ◁ ε_ Y (Yᘁ) ≫ (ρ_ Z).hom

omit [BraidedCategory C] in
theorem apply_bent (g : Y ⟶ Z) :
    (bent g) ▷ Y ≫ applyHom Y Z = (λ_ Y).hom ≫ g :=
  tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight g

def composeHom (X Y Z : C) :
    (Y ⊗ (Xᘁ : C)) ⊗ (Z ⊗ (Yᘁ : C)) ⟶ Z ⊗ (Xᘁ : C) :=
  (β_ _ _).hom ≫ (α_ _ _ _).inv ≫ applyHom Y Z ▷ (Xᘁ : C)

theorem composeHom_bent (f : X ⟶ Y) (g : Y ⟶ Z) :
    joinCols (bent f) (bent g) ≫ composeHom X Y Z = bent (f ≫ g) := by
  have sw : joinCols (bent f) (bent g) ≫ (β_ _ _).hom = joinCols (bent g) (bent f) := by
    unfold joinCols
    rw [Category.assoc,braiding_naturality,braiding_tensorUnit_left]
    monoidal
  rw [composeHom,← Category.assoc,sw]
  calc
    _ = bent f ≫ (λ_ Y).inv ▷ (Xᘁ : C) ≫ (bent g ▷ Y ≫ applyHom Y Z) ▷ (Xᘁ : C) := by
      rw [joinCols,tensorHom_def']
      monoidal
    _ = _ := by
      rw [apply_bent]
      rw [← comp_whiskerRight,Iso.inv_hom_id_assoc]
      simp only [bent,comp_whiskerRight,Category.assoc]

theorem traceHom_bent (p : PivotalStructure C) (f : X ⟶ Y) (g : Y ⟶ X) :
    joinCols (bent f) (bent g) ≫ composeHom X Y X ≫ pivotalCap p X =
      comparisonTrace k p.iso X (f ≫ g) • 𝟙 (𝟙_ C) := by
  rw [← Category.assoc,composeHom_bent]
  simpa only [bentRow,id_whiskerRight,Category.id_comp,Category.comp_id] using
    bent_comp_row k p (f ≫ g) (𝟙 X)

end

theorem Expansion.applyHom :
    Expansion p R w (.prod (A.hom B) A) B (Contraction.applyHom A.eval B.eval) :=
  (move (.assoc B A.dual A)).comp
    ((left B (pure (.cap A))).comp (move (.right B)))

theorem Expansion.composeHom :
    Expansion p R w (.prod (A.hom B) (B.hom D)) (A.hom D)
      (Contraction.composeHom A.eval B.eval D.eval) :=
  (move (.braid (A.hom B) (B.hom D))).comp
    ((move (.symm (.assoc (B.hom D) B A.dual))).comp ((applyHom B D).right A.dual))

end CatLib.Frobenius.Contraction
