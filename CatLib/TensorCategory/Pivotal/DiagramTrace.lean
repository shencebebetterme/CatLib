module

public import CatLib.TensorCategory.Pivotal.PairedTrace
public import CatLib.TensorCategory.Pivotal.Trace

/-!
# Closing a strand of an open planar diagram

In the convention of EGNO, *Tensor Categories*, §4.7, closing the
rightmost strand of `A ⊗ X ⟶ B ⊗ X` uses the **left** quantum trace.
The labels `A` and `B` may differ. Neither a braiding nor a choice of
scalars for `End (𝟙_ C)` is required.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {A B U V X Y D E : C}

/-- Close the right edge of `f : A ⊗ X ⟶ B ⊗ X` with two prescribed bends. -/
def closeRightWith (cup : 𝟙_ C ⟶ X ⊗ D) (cap : X ⊗ D ⟶ 𝟙_ C)
    (f : A ⊗ X ⟶ B ⊗ X) : A ⟶ B :=
  𝟙 A ⊗≫ A ◁ cup ⊗≫ f ▷ D ⊗≫ B ◁ cap ⊗≫ 𝟙 B

/-- Close the left edge of `f : X ⊗ A ⟶ X ⊗ B` with two prescribed bends. -/
def closeLeftWith (cup : 𝟙_ C ⟶ D ⊗ X) (cap : D ⊗ X ⟶ 𝟙_ C)
    (f : X ⊗ A ⟶ X ⊗ B) : A ⟶ B :=
  𝟙 A ⊗≫ cup ▷ A ⊗≫ D ◁ f ⊗≫ cap ▷ B ⊗≫ 𝟙 B

/-- The endomorphism case is the existing `partialTraceRight`. -/
theorem closeRightWith_end (cup : 𝟙_ C ⟶ X ⊗ D) (cap : X ⊗ D ⟶ 𝟙_ C)
    (f : A ⊗ X ⟶ A ⊗ X) :
    closeRightWith cup cap f = partialTraceRight cup cap f := rfl

/-- The endomorphism case is the existing `partialTraceLeft`. -/
theorem closeLeftWith_end (cup : 𝟙_ C ⟶ D ⊗ X) (cap : D ⊗ X ⟶ 𝟙_ C)
    (f : X ⊗ A ⟶ X ⊗ A) :
    closeLeftWith cup cap f = partialTraceLeft cup cap f := rfl

/-- A map `q : D ⟶ E` on the returning strand can be placed at either bend. -/
theorem closeRightWith_slide (q : D ⟶ E) (cup : 𝟙_ C ⟶ X ⊗ D)
    (cap : X ⊗ E ⟶ 𝟙_ C) (f : A ⊗ X ⟶ B ⊗ X) :
    closeRightWith (cup ≫ X ◁ q) cap f = closeRightWith cup (X ◁ q ≫ cap) f := by
  calc
    _ = 𝟙 A ⊗≫ A ◁ cup ⊗≫ ((A ⊗ X) ◁ q ≫ f ▷ E) ⊗≫ B ◁ cap ⊗≫ 𝟙 B := by
      dsimp only [closeRightWith]
      monoidal
    _ = _ := by rw [whisker_exchange]; dsimp only [closeRightWith]; monoidal

/-- Slide `q : D ⟶ E` along the returning strand of a left closure. -/
theorem closeLeftWith_slide (q : D ⟶ E) (cup : 𝟙_ C ⟶ D ⊗ X)
    (cap : E ⊗ X ⟶ 𝟙_ C) (f : X ⊗ A ⟶ X ⊗ B) :
    closeLeftWith (cup ≫ q ▷ X) cap f = closeLeftWith cup (q ▷ X ≫ cap) f := by
  calc
    _ = 𝟙 A ⊗≫ cup ▷ A ⊗≫ (q ▷ (X ⊗ A) ≫ E ◁ f) ⊗≫ cap ▷ B ⊗≫ 𝟙 B := by
      dsimp only [closeLeftWith]
      monoidal
    _ = _ := by rw [← whisker_exchange]; dsimp only [closeLeftWith]; monoidal

/-- The maps `a : U ⟶ A` and `b : B ⟶ V` pass through a right closure. -/
theorem closeRightWith_natural (cup : 𝟙_ C ⟶ X ⊗ D) (cap : X ⊗ D ⟶ 𝟙_ C)
    (a : U ⟶ A) (f : A ⊗ X ⟶ B ⊗ X) (b : B ⟶ V) :
    closeRightWith cup cap (a ▷ X ≫ f ≫ b ▷ X) = a ≫ closeRightWith cup cap f ≫ b := by
  calc
    _ = 𝟙 U ⊗≫ (U ◁ cup ≫ a ▷ (X ⊗ D)) ⊗≫ f ▷ D ⊗≫
        (b ▷ (X ⊗ D) ≫ V ◁ cap) ⊗≫ 𝟙 V := by dsimp only [closeRightWith]; monoidal
    _ = _ := by
      rw [whisker_exchange, ← whisker_exchange b cap]
      dsimp only [closeRightWith]
      monoidal

/-- The maps `a : U ⟶ A` and `b : B ⟶ V` pass through a left closure. -/
theorem closeLeftWith_natural (cup : 𝟙_ C ⟶ D ⊗ X) (cap : D ⊗ X ⟶ 𝟙_ C)
    (a : U ⟶ A) (f : X ⊗ A ⟶ X ⊗ B) (b : B ⟶ V) :
    closeLeftWith cup cap (X ◁ a ≫ f ≫ X ◁ b) = a ≫ closeLeftWith cup cap f ≫ b := by
  calc
    _ = 𝟙 U ⊗≫ (cup ▷ U ≫ (D ⊗ X) ◁ a) ⊗≫ D ◁ f ⊗≫
        ((D ⊗ X) ◁ b ≫ cap ▷ V) ⊗≫ 𝟙 V := by dsimp only [closeLeftWith]; monoidal
    _ = _ := by
      rw [← whisker_exchange cup a, whisker_exchange cap b]
      dsimp only [closeLeftWith]
      monoidal

/-- Close the outside strands in either order, leaving `A ⟶ B` open. -/
theorem closeWith_interchange (u : 𝟙_ C ⟶ D ⊗ X) (v : D ⊗ X ⟶ 𝟙_ C)
    (a : 𝟙_ C ⟶ Y ⊗ E) (b : Y ⊗ E ⟶ 𝟙_ C) (f : X ⊗ (A ⊗ Y) ⟶ X ⊗ (B ⊗ Y)) :
    closeRightWith a b (closeLeftWith u v f) =
      closeLeftWith u v (closeRightWith a b ((α_ X A Y).hom ≫ f ≫ (α_ X B Y).inv)) := by
  calc
    _ = 𝟙 A ⊗≫ (((𝟙_ C) ⊗ A) ◁ a ≫ (u ▷ A) ▷ (Y ⊗ E)) ⊗≫
        (D ◁ f) ▷ E ⊗≫ ((v ▷ B) ▷ (Y ⊗ E) ≫ ((𝟙_ C) ⊗ B) ◁ b) ⊗≫ 𝟙 B := by
      dsimp only [closeRightWith, closeLeftWith]
      monoidal
    _ = _ := by
      rw [whisker_exchange, ← whisker_exchange (v ▷ B) b]
      dsimp only [closeRightWith, closeLeftWith]
      monoidal

namespace PivotalStructure
variable [RightRigidCategory C] (p : PivotalStructure C)

/-- Right partial closure `Hom(A ⊗ X, B ⊗ X) → Hom(A,B)` with pivot `p`. -/
def closeRight (f : A ⊗ X ⟶ B ⊗ X) : A ⟶ B :=
  closeRightWith (η_ X (Xᘁ)) (bidualCap (X := X) (p.iso.app X)) f

/-- Left partial closure `Hom(X ⊗ A, X ⊗ B) → Hom(A,B)` with pivot `p`. -/
def closeLeft (f : X ⊗ A ⟶ X ⊗ B) : A ⟶ B :=
  closeLeftWith (rotationCup p X) (ε_ X (Xᘁ)) f

/-- Composition on the open strand commutes with `p.closeRight`. -/
theorem closeRight_natural (a : U ⟶ A) (f : A ⊗ X ⟶ B ⊗ X) (b : B ⟶ V) :
    p.closeRight (a ▷ X ≫ f ≫ b ▷ X) = a ≫ p.closeRight f ≫ b :=
  closeRightWith_natural _ _ _ _ _

/-- Composition on the open strand commutes with `p.closeLeft`. -/
theorem closeLeft_natural (a : U ⟶ A) (f : X ⊗ A ⟶ X ⊗ B) (b : B ⟶ V) :
    p.closeLeft (X ◁ a ≫ f ≫ X ◁ b) = a ≫ p.closeLeft f ≫ b :=
  closeLeftWith_natural _ _ _ _ _

/-- Slide `g : X ⟶ Y` across the pivotal cap as its right mate. -/
theorem bidualCap_dinatural (g : X ⟶ Y) :
    g ▷ (Yᘁ : C) ≫ bidualCap (X := Y) (p.iso.app Y) =
      X ◁ gᘁ ≫ bidualCap (X := X) (p.iso.app X) := by
  have h : g ≫ p.iso.hom.app Y = p.iso.hom.app X ≫ (gᘁ)ᘁ := p.iso.hom.naturality g
  dsimp only [bidualCap, Iso.app_hom]
  rw [← Category.assoc, ← comp_whiskerRight, h, comp_whiskerRight, Category.assoc,
    rightAdjointMate_comp_evaluation]
  exact (whisker_exchange_assoc (p.iso.hom.app X) (rightAdjointMate g) _).symm

/-- Dinaturality slides `g : X ⟶ Y` around a right closure. -/
theorem closeRight_dinatural (g : X ⟶ Y) (f : A ⊗ Y ⟶ B ⊗ X) :
    p.closeRight (f ≫ B ◁ g) = p.closeRight (A ◁ g ≫ f) := by
  calc
    _ = 𝟙 A ⊗≫ A ◁ η_ Y (Yᘁ) ⊗≫ f ▷ (Yᘁ : C) ⊗≫
        B ◁ (g ▷ (Yᘁ : C) ≫ bidualCap (X := Y) (p.iso.app Y)) ⊗≫ 𝟙 B := by
      dsimp only [closeRight, closeRightWith]
      monoidal
    _ = 𝟙 A ⊗≫ A ◁ η_ Y (Yᘁ) ⊗≫ (f ▷ (Yᘁ : C) ≫ (B ⊗ X) ◁ gᘁ) ⊗≫
        B ◁ bidualCap (X := X) (p.iso.app X) ⊗≫ 𝟙 B := by rw [bidualCap_dinatural]; monoidal
    _ = 𝟙 A ⊗≫ A ◁ (η_ Y (Yᘁ) ≫ Y ◁ gᘁ) ⊗≫ f ▷ (Xᘁ : C) ⊗≫
        B ◁ bidualCap (X := X) (p.iso.app X) ⊗≫ 𝟙 B := by rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [coevaluation_comp_rightAdjointMate]
      dsimp only [closeRight, closeRightWith]
      monoidal

/-- Dinaturality slides `g : X ⟶ Y` around a left closure. -/
theorem closeLeft_dinatural (g : X ⟶ Y) (f : Y ⊗ A ⟶ X ⊗ B) :
    p.closeLeft (f ≫ g ▷ B) = p.closeLeft (g ▷ A ≫ f) := by
  calc
    _ = 𝟙 A ⊗≫ rotationCup p Y ▷ A ⊗≫ (Yᘁ : C) ◁ f ⊗≫
        (((Yᘁ : C) ◁ g ≫ ε_ Y (Yᘁ)) ▷ B) ⊗≫ 𝟙 B := by
      dsimp only [closeLeft, closeLeftWith]
      monoidal
    _ = 𝟙 A ⊗≫ rotationCup p Y ▷ A ⊗≫ ((Yᘁ : C) ◁ f ≫ gᘁ ▷ (X ⊗ B)) ⊗≫
        ε_ X (Xᘁ) ▷ B ⊗≫ 𝟙 B := by rw [← rightAdjointMate_comp_evaluation]; monoidal
    _ = 𝟙 A ⊗≫ (rotationCup p Y ≫ gᘁ ▷ Y) ▷ A ⊗≫ (Xᘁ : C) ◁ f ⊗≫
        ε_ X (Xᘁ) ▷ B ⊗≫ 𝟙 B := by rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [rotationCup_dinatural]
      dsimp only [closeLeft, closeLeftWith]
      monoidal

/-- Closing the two outer strands of `X ⊗ A ⊗ Y ⟶ X ⊗ B ⊗ Y` commutes. -/
theorem close_interchange (f : X ⊗ (A ⊗ Y) ⟶ X ⊗ (B ⊗ Y)) :
    p.closeRight (p.closeLeft f) =
      p.closeLeft (p.closeRight ((α_ X A Y).hom ≫ f ≫ (α_ X B Y).inv)) :=
  closeWith_interchange _ _ _ _ _

end PivotalStructure
end CatLib
