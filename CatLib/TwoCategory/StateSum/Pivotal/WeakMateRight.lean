/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:22:08 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.WeakMate

/-! # Naturality of the loop mate comparison in its last strand

Present the same interchange and cap pasting as natural isomorphisms
in the last loop. Their components agree definitionally with the
first-variable presentation. Faithfulness of the cap then detects
the required naturality equation.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Bicategory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {B : Type*} [Bicategory B]

namespace Mate
variable {X Y : B} (f : X ⟶ Y) (E D : B)

/-- The same product square as `squareLeftIso`, now natural in the second variable. -/
def squareRightIso :
    pre (show (X,E) ⟶ (Y,E) from (f,𝟙 E)) ((sectR Y B).toPseudofunctor.mapFunctor E D) ≅
      post ((sectR X B).toPseudofunctor.mapFunctor E D) (show (X,D) ⟶ (Y,D) from (f,𝟙 D)) :=
  NatIso.ofComponents
    (fun q => Iso.prod ((ρ_ f) ≪≫ (λ_ f).symm) ((λ_ q) ≪≫ (ρ_ q).symm)) (by
      intro q r v
      apply Prod.ext
      · change f ◁ 𝟙 (𝟙 Y) ≫ _ = _ ≫ 𝟙 (𝟙 X) ▷ f
        simp
      · change 𝟙 E ◁ v ≫ (λ_ r).hom ≫ (ρ_ r).inv =
          ((λ_ q).hom ≫ (ρ_ q).inv) ≫ v ▷ 𝟙 D
        rw [leftUnitor_naturality_assoc, rightUnitor_inv_naturality, Category.assoc])

variable (T : B × B ⥤ᵖ B)

/-- Interchange for a weak tensor, natural in the right variable. -/
def weakExchangeRight :
    pre (((sectL B E).toPseudofunctor.comp T).map f)
      (((sectR Y B).toPseudofunctor.comp T).mapFunctor E D) ≅
    post (((sectR X B).toPseudofunctor.comp T).mapFunctor E D)
      (((sectL B D).toPseudofunctor.comp T).map f) :=
  (before T (show (X,E) ⟶ (Y,E) from (f,𝟙 E))
    ((sectR Y B).toPseudofunctor.mapFunctor E D)).symm ≪≫
    Functor.isoWhiskerRight (squareRightIso f E D) (T.mapFunctor (X,E) (Y,D)) ≪≫
    after T ((sectR X B).toPseudofunctor.mapFunctor E D) (show (X,D) ⟶ (Y,D) from (f,𝟙 D))

theorem weakExchangeRight_app (q : E ⟶ D) :
    (weakExchangeRight f E D T).app q = (weakExchangeLeft X Y q T).app f := by
  apply Iso.ext
  rfl

end Mate

namespace LoopDual
variable {T : B × B ⥤ᵖ B} {I X : B} (d : LoopDual T I X)

/-- Pass a varying last loop across the cap and the fixed first loop. -/
def slideProductRight (f : X ⟶ X) :
    precomp X f ⋙ d.CR ≅ (d.mate ⋙ d.L.mapFunctor d.dual d.dual) ⋙ postcomp _ (d.CR.obj f) :=
  let H := d.mate ⋙ d.L.mapFunctor d.dual d.dual
  let r := d.R.map f
  Functor.isoWhiskerRight (Mate.before d.R f (𝟭 (X ⟶ X))) (postcomp _ d.ev) ≪≫
    Functor.isoWhiskerLeft (d.R.mapFunctor X X) (associatorNatIsoMiddle r d.ev) ≪≫
    Functor.isoWhiskerRight d.slide.symm (precomp I r) ≪≫
    Functor.isoWhiskerLeft H (associatorNatIsoMiddle r d.ev).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft d.mate (Mate.weakExchangeRight f d.dual d.dual T))
      (postcomp _ d.ev) ≪≫
    Functor.isoWhiskerLeft H (associatorNatIsoLeft _ r d.ev)

/-- A variable first loop on the dual sheet precedes the capped last loop. -/
def capProductRight (p : d.dual ⟶ d.dual) :
    postcomp d.dual p ⋙ d.CL ≅ d.L.mapFunctor d.dual d.dual ⋙ postcomp _ (d.CL.obj p) :=
  Functor.isoWhiskerRight (Mate.after d.L (𝟭 (d.dual ⟶ d.dual)) p) (postcomp _ d.ev) ≪≫
    Functor.isoWhiskerLeft (d.L.mapFunctor d.dual d.dual) (associatorNatIsoLeft _ (d.L.map p) d.ev)

/-- Reversal of the product after capping, natural in the second loop. -/
def pairCapRight (f : X ⟶ X) :
    (precomp X f ⋙ d.mate) ⋙ d.CL ≅ (d.mate ⋙ postcomp d.dual (d.mate.obj f)) ⋙ d.CL :=
  Functor.isoWhiskerLeft (precomp X f) d.slide ≪≫
    d.slideProductRight f ≪≫
    Functor.isoWhiskerLeft (d.mate ⋙ d.L.mapFunctor d.dual d.dual)
      ((postcomposing _ _ _).mapIso (d.slide.app f).symm) ≪≫
    Functor.isoWhiskerLeft d.mate (d.capProductRight (d.mate.obj f)).symm

theorem pairCapRight_app (f g : X ⟶ X) :
    (d.pairCapRight f).hom.app g = (d.pairCap g).hom.app f := rfl

/-- A coupon on the last loop passes to the first loop. -/
theorem natural_right (f : X ⟶ X) {g g' : X ⟶ X} (v : g ⟶ g') :
    d.mate.map (f ◁ v) ≫ (d.pair f g').hom =
      (d.pair f g).hom ≫ d.mate.map v ▷ d.mate.obj f := by
  apply d.CL.map_injective
  simp only [Functor.map_comp, pair, Functor.preimageIso_hom, Functor.map_preimage,
    Iso.app_hom, ← pairCapRight_app]
  exact (d.pairCapRight f).hom.naturality v

end LoopDual
end CatLib.TwoCategory.StateSum
