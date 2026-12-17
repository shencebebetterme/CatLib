/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:16:02 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.WeakLoop
public import CatLib.TwoCategory.StateSum.Pivotal.MateProductLeft

/-! # Loop mates for a weak tensor

A cap identifies loops on either sheet with arrows to the unit. Transport
along these equivalences constructs the mate. Its reversed product comparison
comes from exchanging the two tensor variables in the product bicategory.
Keeping this exchange natural in the first strand gives the coupon equation.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Bicategory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {B : Type*} [Bicategory B]

namespace Mate
variable {D E : B} (X Y : B) (q : E ⟶ D)

/-- Slide a varying strand past a fixed one in the product bicategory.
The two components use the unitors in opposite directions. -/
def squareLeftIso :
    post ((sectL B E).toPseudofunctor.mapFunctor X Y) (show (Y,E) ⟶ (Y,D) from (𝟙 Y,q)) ≅
      pre (show (X,E) ⟶ (X,D) from (𝟙 X,q)) ((sectL B D).toPseudofunctor.mapFunctor X Y) :=
  NatIso.ofComponents
    (fun f => Iso.prod ((ρ_ f) ≪≫ (λ_ f).symm) ((λ_ q) ≪≫ (ρ_ q).symm)) (by
      intro f g u
      apply Prod.ext
      · change u ▷ 𝟙 Y ≫ (ρ_ g).hom ≫ (λ_ g).inv =
          ((ρ_ f).hom ≫ (λ_ f).inv) ≫ 𝟙 X ◁ u
        rw [rightUnitor_naturality_assoc, leftUnitor_inv_naturality, Category.assoc]
      · change 𝟙 (𝟙 E) ▷ q ≫ _ = _ ≫ q ◁ 𝟙 (𝟙 D)
        simp)

variable (T : B × B ⥤ᵖ B)

/-- Interchange for a weak tensor, natural in the left variable. -/
def weakExchangeLeft :
    post (((sectL B E).toPseudofunctor.comp T).mapFunctor X Y)
      (((sectR Y B).toPseudofunctor.comp T).map q) ≅
    pre (((sectR X B).toPseudofunctor.comp T).map q)
      (((sectL B D).toPseudofunctor.comp T).mapFunctor X Y) :=
  (after T ((sectL B E).toPseudofunctor.mapFunctor X Y)
    (show (Y,E) ⟶ (Y,D) from (𝟙 Y,q))).symm ≪≫
    Functor.isoWhiskerRight (squareLeftIso X Y q) (T.mapFunctor (X,E) (Y,D)) ≪≫
    before T (show (X,E) ⟶ (X,D) from (𝟙 X,q)) ((sectL B D).toPseudofunctor.mapFunctor X Y)

end Mate

/-- Duality at the level of loops: capping from either side is an equivalence. -/
structure LoopDual (T : B × B ⥤ᵖ B) (I X : B) where
  dual : B
  ev : T.obj (X,dual) ⟶ I
  right : (LoopTurn.cap ((sectL B dual).toPseudofunctor.comp T) X rfl ev).IsEquivalence
  left : (LoopTurn.cap ((sectR X B).toPseudofunctor.comp T) dual rfl ev).IsEquivalence

namespace LoopDual
variable {T : B × B ⥤ᵖ B} {I X : B} (d : LoopDual T I X)

/-- Tensor on the right by the dual sheet. -/
abbrev R := (sectL B d.dual).toPseudofunctor.comp T
/-- Tensor on the left by the original sheet. -/
abbrev L (_ : LoopDual T I X) := (sectR X B).toPseudofunctor.comp T

abbrev CR := LoopTurn.cap d.R X rfl d.ev
abbrev CL := LoopTurn.cap d.L d.dual rfl d.ev

instance : d.CR.IsEquivalence := d.right
instance : d.CL.IsEquivalence := d.left

/-- The mate of a loop, obtained by moving it through the cap. -/
def mate : (X ⟶ X) ⥤ (d.dual ⟶ d.dual) := d.CR ⋙ d.CL.inv

instance : d.mate.IsEquivalence := by unfold mate; infer_instance

/-- The defining isomorphism sliding mates through the cap. -/
def slide : d.mate ⋙ d.CL ≅ d.CR :=
  Functor.isoWhiskerLeft d.CR d.CL.asEquivalence.counitIso

/-- Both identities cap to the evaluation itself. -/
def unit : d.mate.obj (𝟙 X) ≅ 𝟙 d.dual :=
  d.CL.preimageIso (d.slide.app (𝟙 X) ≪≫
    (d.R.mapId X ▷ᵢ d.ev) ≪≫ (d.L.mapId d.dual ▷ᵢ d.ev).symm)

/-- Bring the last loop around the cap and past a variable first loop. -/
def slideProduct (g : X ⟶ X) :
    postcomp X g ⋙ d.CR ≅ d.CR ⋙ precomp I (d.L.map (d.mate.obj g)) :=
  let F := d.R.mapFunctor X X
  let q := d.mate.obj g
  let l := d.L.map q
  Functor.isoWhiskerRight (Mate.after d.R (𝟭 (X ⟶ X)) g) (postcomp _ d.ev) ≪≫
    Functor.isoWhiskerLeft F (associatorNatIsoLeft _ (d.R.map g) d.ev) ≪≫
    Functor.isoWhiskerLeft F ((postcomposing _ _ _).mapIso (d.slide.app g).symm) ≪≫
    Functor.isoWhiskerLeft F (associatorNatIsoLeft _ l d.ev).symm ≪≫
    Functor.isoWhiskerRight (Mate.weakExchangeLeft X X q T) (postcomp _ d.ev) ≪≫
    Functor.isoWhiskerLeft F (associatorNatIsoMiddle l d.ev)

/-- Capping a product on the dual sheet leaves its first loop outside. -/
def capProduct (q : d.dual ⟶ d.dual) :
    precomp d.dual q ⋙ d.CL ≅ d.CL ⋙ precomp I (d.L.map q) :=
  Functor.isoWhiskerRight (Mate.before d.L q (𝟭 (d.dual ⟶ d.dual))) (postcomp _ d.ev) ≪≫
    Functor.isoWhiskerLeft (d.L.mapFunctor d.dual d.dual) (associatorNatIsoMiddle (d.L.map q) d.ev)

/-- Reversal of a product, first compared after capping. -/
def pairCap (g : X ⟶ X) :
    (postcomp X g ⋙ d.mate) ⋙ d.CL ≅ (d.mate ⋙ precomp d.dual (d.mate.obj g)) ⋙ d.CL :=
  Functor.isoWhiskerLeft (postcomp X g) d.slide ≪≫
    d.slideProduct g ≪≫
    Functor.isoWhiskerRight d.slide.symm (precomp I (d.L.map (d.mate.obj g))) ≪≫
    Functor.isoWhiskerLeft d.mate (d.capProduct (d.mate.obj g)).symm

/-- The mate reverses horizontal composition. -/
def pair (f g : X ⟶ X) : d.mate.obj (f ≫ g) ≅ d.mate.obj g ≫ d.mate.obj f :=
  d.CL.preimageIso ((d.pairCap g).app f)

/-- A coupon on the first loop passes to the last loop. -/
theorem natural {f f' : X ⟶ X} (u : f ⟶ f') (g : X ⟶ X) :
    d.mate.map (u ▷ g) ≫ (d.pair f' g).hom =
      (d.pair f g).hom ≫ d.mate.obj g ◁ d.mate.map u := by
  apply d.CL.map_injective
  simp only [Functor.map_comp, pair, Functor.preimageIso_hom, Functor.map_preimage]
  exact (d.pairCap g).hom.naturality u

end LoopDual
end CatLib.TwoCategory.StateSum
