/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:00:59 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.CapMate

/-! # The left object mate and its adjoint coordinates

Douglas–Reutter, Definition 2.2.4. The strand `#f` uses the negative
folds of its endpoints. Reversing the strand `(f*)#` gives an
isomorphic 1-morphism by compatibility with tensoring and C5.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B} {X Y : B}

/-- Reverse a strand followed by a change of target. -/
def starPostTransport (P : Planar B) {Z : B} (p : Y = Z) (f : X ⟶ Y) :
    (P.dual (f ≫ eqToHom p)).star ≅ eqToHom p.symm ≫ (P.dual f).star := by
  subst Z
  rw [eqToHom_refl, Strict.comp_id, Strict.id_comp]

namespace Surface
variable (S : Surface G)

/-- The left mate `#f : Y# ⟶ X#` first inserts the cup `I ⟶ X ⊗ X#`,
then tensors `f` between `Y#` and `X#`, and closes `Y# ⊗ Y`. -/
abbrev leftSharp (X Y : B) : (X ⟶ Y) ⥤ (S.dual Y ⟶ S.dual X) :=
  (rightTensor G (S.dual X)).mapFunctor X Y ⋙ precomp _ (S.negative X).coev ⋙
    (leftTensor G (S.dual Y)).mapFunctor _ _ ⋙
    postcomp _ (eqToHom (G.assoc_obj (S.dual Y) Y (S.dual X)).symm ≫
      G.R (S.negative Y).ev (S.dual X) ≫ eqToHom (G.left_obj (S.dual X))) ⋙
    precomp _ (eqToHom (G.right_obj (S.dual Y)).symm)

variable {S} (d : S.FoldAdjoints)

/-- The adjoint of the positive coevaluation is the negative evaluation by C5. -/
def FoldAdjoints.coevStar (Y : B) :
    (S.planar.dual (S.positive Y).coev).star ≅ (S.negative Y).ev :=
  conjugateIsoEquiv (S.planar.dual (S.positive Y).coev).out
    (S.planar.dual (S.negative Y).ev).back (d.negative Y)

/-- The two formulas for the left mate are related by `#f ≅ ((f*)#)*`.
This compares their underlying strands independently of any ribbon law. -/
def FoldAdjoints.leftSharp_iso (f : X ⟶ Y) :
    (S.leftSharp X Y).obj f ≅
      (S.planar.dual ((S.sharp Y X).obj (S.planar.dual f).star)).star := by
  let P := S.planar
  let A := S.dual X
  let D := S.dual Y
  let h := G.R (P.dual f).star A ≫ (S.positive X).ev
  let v := G.R (S.positive Y).coev A
  let i : (P.dual h).star ≅ (S.negative X).coev ≫ G.R f A :=
    (S.compatible.comp _ _).iso ≪≫
    whiskerRightIso (d.positive X) _ ≪≫
    whiskerLeftIso _ ((S.right A (P.dual f).star).iso ≪≫
      (rightTensor G A).map₂Iso (S.compatible.flip f).iso)
  let j : (P.dual v).star ≅ G.R (S.negative Y).ev A :=
    (S.right A (S.positive Y).coev).iso ≪≫ (rightTensor G A).map₂Iso (d.coevStar Y)
  let a : (P.dual (G.L D h ≫ eqToHom (G.right_obj D))).star ≅
      eqToHom (G.right_obj D).symm ≫ G.L D ((S.negative X).coev ≫ G.R f A) :=
    starPostTransport P (G.right_obj D) (G.L D h) ≪≫
    whiskerLeftIso _ ((S.left D h).iso ≪≫ (leftTensor G D).map₂Iso i)
  let b : (P.dual (eqToHom (G.left_obj A).symm ≫ v ≫ G.α D Y A)).star ≅
      eqToHom (G.assoc_obj D Y A).symm ≫ G.R (S.negative Y).ev A ≫ eqToHom (G.left_obj A) :=
    starTransport P (G.left_obj A).symm (G.assoc_obj D Y A) v ≪≫
    whiskerLeftIso _ (whiskerRightIso j _)
  symm
  refine (S.compatible.comp (eqToHom (G.left_obj A).symm ≫ v ≫ G.α D Y A)
    (G.L D h ≫ eqToHom (G.right_obj D))).iso ≪≫
    whiskerRightIso a _ ≪≫ whiskerLeftIso _ b ≪≫ α_ _ _ _

end Surface
end CatLib.TwoCategory.StateSum
