/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:47:42 +08:00
-/
module

public import CatLib.TwoCategory.Local.Gray.Square
public import CatLib.TwoCategory.Gray.Braided.Half

/-! # Closure of the locality equation under composition

The comparison of a composite map is the paste of the two action
comparisons with the compositor of right tensoring. Equation (24)
is preserved by this operation by pseudonaturality of both crossings
and interchange. The argument is independent of equations (9) and
(10) for the underlying module maps.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

namespace Crossing
open scoped CategoryTheory.Prod
variable (c : Crossing G) (X : B)

/-- Restrict the crossing in the second variable. The left and right
unitors at an identity agree, so the swapped section has the required
compositor for tensoring on the left. -/
def restrictSecond : Pseudofunctor.StrongTrans (G.tensoringRight X).toPseudofunctor
    (G.tensoringLeft X).toPseudofunctor where
  app Y := c.atPair Y X
  naturality g := c.slide g (𝟙 X)
  naturality_naturality {Y Z f g} η :=
    c.naturality_naturality (a := (Y,X)) (b := (Z,X)) (f := (f,𝟙 X)) (g := (g,𝟙 X))
      (η ×ₘ 𝟙 (𝟙 X))
  naturality_id Y := by
    let u := Morita.restrictTrans (Bicategory.Prod.sectL B X).toPseudofunctor c
    have w := u.naturality_id Y
    have e : (((Bicategory.Prod.sectL B X).toPseudofunctor.comp
        ((Bicategory.Prod.swap B B).toPseudofunctor.comp G.tensor)).mapId Y).hom =
        ((G.tensoringLeft X).mapId Y).hom := by
      change G.tensor.map₂ (𝟙 _) ≫ G.tensor.map₂ (𝟙 _) ≫ _ = G.tensor.map₂ (𝟙 _) ≫ _
      rw [G.tensor.map₂_id, Category.id_comp]
      rfl
    rw [← e]
    exact w
  naturality_comp {Y Y' Y''} f g := by
    let u := Morita.restrictTrans (Bicategory.Prod.sectL B X).toPseudofunctor c
    have w := u.naturality_comp f g
    have e : (((Bicategory.Prod.sectL B X).toPseudofunctor.comp
        ((Bicategory.Prod.swap B B).toPseudofunctor.comp G.tensor)).mapComp f g).hom =
        ((G.tensoringLeft X).mapComp f g).hom := by
      change G.tensor.map₂ (a := (X,Y)) (b := (X,Y'')) (f := (𝟙 X,f ≫ g))
        (g := (𝟙 X ≫ 𝟙 X,f ≫ g)) ((λ_ (𝟙 X)).inv ×ₘ 𝟙 (f ≫ g)) ≫ G.tensor.map₂ (𝟙 _) ≫ _ =
        G.tensor.map₂ (a := (X,Y)) (b := (X,Y'')) (f := (𝟙 X,f ≫ g))
        (g := (𝟙 X ≫ 𝟙 X,f ≫ g)) ((ρ_ (𝟙 X)).inv ×ₘ 𝟙 (f ≫ g)) ≫ _
      have k : (λ_ (𝟙 X)).inv = (ρ_ (𝟙 X)).inv := by
        rw [Strict.rightUnitor_eqToIso, Strict.leftUnitor_eqToIso]
      rw [k, G.tensor.map₂_id]
      exact congrArg (fun t => G.tensor.map₂ (a := (X,Y)) (b := (X,Y'')) (f := (𝟙 X,f ≫ g))
        (g := (𝟙 X ≫ 𝟙 X,f ≫ g)) ((ρ_ (𝟙 X)).inv ×ₘ 𝟙 (f ≫ g)) ≫ t)
        (Category.id_comp _)
    rw [← e]
    exact w

end Crossing

namespace Algebra.RightModule
variable {A X Y Z : B} {S : Algebra G A} {b : Braiding G} {k : S.Braided b}
    {M : S.RightModule X} {N : S.RightModule Y} {P : S.RightModule Z}

open Square Crossing

/-- The comparison on the composite of two right module maps,
oriented from the target action to the source action. -/
def Map.compSquare (F : M.Map N) (H : N.Map P) :
    G.R (F.hom ≫ H.hom) A ≫ P.act ≅ M.act ≫ F.hom ≫ H.hom :=
  Square.change (stack F.act.symm H.act.symm) ((G.tensoringRight A).mapComp F.hom H.hom)
    (Iso.refl _)

namespace Holonomy
variable (h : M.Holonomy k) (t : N.Holonomy k) (r : P.Holonomy k) (F : M.Map N) (H : N.Map P)

/-- Pass a composite map through both crossings and the action. -/
def compAround (b : Braiding G) :
    G.R (F.hom ≫ H.hom) A ≫ b.braid.atPair Z A ≫ b.braid.atPair A Z ≫ P.act ≅
      (b.braid.atPair X A ≫ b.braid.atPair A X ≫ M.act) ≫ F.hom ≫ H.hom :=
  Crossing.paste (b.braid.slide (F.hom ≫ H.hom) (𝟙 A))
    (Crossing.paste (b.braid.slide (𝟙 A) (F.hom ≫ H.hom)) (F.compSquare H))

/-- Sliding the two maps as a composite or sliding successively gives
the same 2-cell after applying the compositor. -/
theorem compAround_eq (b : Braiding G) :
    compAround F H b = Square.change (stack (around b F) (around b H))
       ((G.tensoringRight A).mapComp F.hom H.hom) (Iso.refl _) := by
  have e : b.braid.slide (F.hom ≫ H.hom) (𝟙 A) =
      Square.change (stack (b.braid.slide F.hom (𝟙 A)) (b.braid.slide H.hom (𝟙 A)))
        ((G.tensoringRight A).mapComp F.hom H.hom) ((G.tensoringLeft A).mapComp F.hom H.hom) :=
    naturality_stack (b.braid.restrictSecond A) _ _
  have d : b.braid.slide (𝟙 A) (F.hom ≫ H.hom) =
      Square.change (stack (b.braid.slide (𝟙 A) F.hom) (b.braid.slide (𝟙 A) H.hom))
        ((G.tensoringLeft A).mapComp F.hom H.hom) ((G.tensoringRight A).mapComp F.hom H.hom) :=
    naturality_stack (b.braid.restrict A) _ _
  unfold compAround Map.compSquare around
  erw [e, d, paste_change, paste_change, Square.interchange, Square.interchange]

/-- Pasting the action comparisons of two local maps again satisfies (24). -/
theorem compatible_comp (l : h.Compatible t F) (m : t.Compatible r H) :
    compAround F H b ≪≫ whiskerRightIso h.hol (F.hom ≫ H.hom) =
      whiskerLeftIso (G.R (F.hom ≫ H.hom) A) r.hol ≪≫ F.compSquare H := by
  rw [compAround_eq]
  exact change_natural _ _ _ _ _ _
    (Square.natural _ _ _ _ _ _ _ ((compatible_iff _ _ _).mp l) ((compatible_iff _ _ _).mp m))

end Holonomy
end Algebra.RightModule
end CatLib.TwoCategory.Gray
