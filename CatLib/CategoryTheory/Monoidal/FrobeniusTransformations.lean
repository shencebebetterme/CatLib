/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:15:58 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FrobeniusPairing
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # Invertibility from compatibility with duality

Day and Pastro, *Note on Frobenius monoidal functors*, Proposition 7.
For two maps between dual pairs, preservation of the cup and cap forces
the mate of the second map to invert the first. Applied to the transported
pairings this proves pointwise invertibility for transformations preserving
the monoidal and comonoidal structures.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]

/-- Given `X ⊣ Y` and `X' ⊣ Y'`, a map `f : X ⟶ X'` preserving both
dualities together with `g : Y ⟶ Y'` is inverted by the left mate of `g`. -/
theorem isIso_of_pairing_maps {X Y X' Y' : C}
    [p : ExactPairing X Y] [q : ExactPairing X' Y'] (f : X ⟶ X') (g : Y ⟶ Y')
    (cup : η_ X Y ≫ (f ⊗ₘ g) = η_ X' Y')
    (cap : (g ⊗ₘ f) ≫ ε_ X' Y' = ε_ X Y) : IsIso f := by
  let : HasLeftDual Y := ⟨X⟩
  let : HasLeftDual Y' := ⟨X'⟩
  let h : X' ⟶ X := ᘁg
  have ev : Y ◁ h ≫ ε_ X Y = g ▷ X' ≫ ε_ X' Y' := leftAdjointMate_comp_evaluation g
  have coev : η_ X' Y' ≫ h ▷ Y' = η_ X Y ≫ X ◁ g := coevaluation_comp_leftAdjointMate g
  refine ⟨h, ?_, ?_⟩
  · have e : Y ◁ (f ≫ h) ≫ ε_ X Y = Y ◁ 𝟙 X ≫ ε_ X Y := by
      rw [whiskerLeft_comp, Category.assoc, ev, ← Category.assoc, ← tensorHom_def',
        cap, whiskerLeft_id, Category.id_comp]
    apply (cancel_mono (ρ_ X).inv).mp
    exact (tensorLeftHomEquiv_whiskerLeft_comp_evaluation (Z := Y) (f ≫ h)).symm.trans
      ((congrArg (tensorLeftHomEquiv X X Y (𝟙_ C)) e).trans
        (tensorLeftHomEquiv_whiskerLeft_comp_evaluation (Z := Y) (𝟙 X)))
  · have e : η_ X' Y' ≫ (h ≫ f) ▷ Y' = η_ X' Y' ≫ (𝟙 X') ▷ Y' := by
      rw [comp_whiskerRight, ← Category.assoc, coev, Category.assoc, ← tensorHom_def',
        cup, id_whiskerRight, Category.comp_id]
    apply (cancel_epi (λ_ X').hom).mp
    simpa only [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight] using
      congrArg (tensorRightHomEquiv (𝟙_ C) X' Y' X').symm e

/-- Comonoidality of `a : F ⟶ G` means it commutes with both the counit
`η` and the splitting `δ` of the oplax structures. -/
class IsComonoidal {F G : C ⥤ D} [F.OplaxMonoidal] [G.OplaxMonoidal] (a : F ⟶ G) : Prop where
  counit : a.app (𝟙_ C) ≫ η G = η F
  tensor (X Y : C) : a.app (X ⊗ Y) ≫ δ G X Y = δ F X Y ≫ (a.app X ⊗ₘ a.app Y)

variable {F G : C ⥤ D} [F.LaxMonoidal] [F.OplaxMonoidal] [G.LaxMonoidal] [G.OplaxMonoidal]
  [IsFrobeniusMonoidal F] [IsFrobeniusMonoidal G]
  (a : F ⟶ G) [a.IsMonoidal] [IsComonoidal a]

/-- At each dualizable object `X`, the maps `a.app X` and `a.app Y`
preserve the two pairings induced from `X ⊣ Y`. -/
theorem isIso_app_of_pairing (X Y : C) [ExactPairing X Y] : IsIso (a.app X) := by
  let := mapFrobeniusPairing F X Y
  let := mapFrobeniusPairing G X Y
  apply isIso_of_pairing_maps (a.app X) (a.app Y)
  · change (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫ _ = ε G ≫ G.map (η_ X Y) ≫ δ G X Y
    rw [Category.assoc, Category.assoc, ← IsComonoidal.tensor, a.naturality_assoc,
      ← Category.assoc, NatTrans.IsMonoidal.unit]
  · change _ ≫ μ G Y X ≫ G.map (ε_ X Y) ≫ η G = μ F Y X ≫ F.map (ε_ X Y) ≫ η F
    rw [← Category.assoc, ← NatTrans.IsMonoidal.tensor, Category.assoc,
      ← a.naturality_assoc, IsComonoidal.counit]

/-- On a right rigid source a monoidal and comonoidal transformation between
Frobenius monoidal functors is a natural isomorphism. -/
theorem isIso_of_monoidal_comonoidal [RightRigidCategory C] : IsIso a := by
  let (X : C) : IsIso (a.app X) := isIso_app_of_pairing a X (Xᘁ)
  exact NatIso.isIso_of_isIso_app a

end CatLib
