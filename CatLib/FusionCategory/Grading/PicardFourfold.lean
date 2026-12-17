/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:55:35 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardMoves
public import CatLib.FusionCategory.Morita.BalancedSchur

/-! # Descent of the pentagon loop to one component

The generators of the left-associated product of four pieces are the maps
in each of the four positions and the three balancing moves. Naturality and
the four triple-product compatibility diagrams suffice for the pentagon
automorphism to descend to an actual module endomorphism of the identity.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory Limits OrthogonalSum
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)} [Category.{u} B]
    [FusionCategory k B] (P : PicardMultiplication k G B)

/-- The family of pure tensors `(((w ⊠ x) ⊠ y) ⊠ z)` in degree `((gh)l)r`. -/
def fourGenerators (g h l r : G) :=
  (((BalancedGenerators.single B B (P.piece g).carrier).mul (P.product g h).outer).mul
    (P.product (g*h) l).outer).mul (P.product ((g*h)*l) r).outer

/-- Three applications of the balanced universal property give full
faithfulness of restriction on the fourfold product. -/
theorem fourGenerators_isDense (g h l r : G) : (P.fourGenerators g h l r).IsDense k :=
  (((BalancedGenerators.single_isDense k).mul (P.product g h) (P.piece g).rightBy).mul
    (P.product (g*h) l) (P.piece (g*h)).rightBy).mul
      (P.product ((g*h)*l) r) (P.piece ((g*h)*l)).rightBy

/-- Tuples indexing the generators of a fourfold product. -/
abbrev Four (g h l r : G) :=
  (((P.piece g).carrier × (P.piece h).carrier) × (P.piece l).carrier) × (P.piece r).carrier

variable (a : P.Reassociation) {g h l r : G}
local notation "tensorA" => OrthogonalSum.Products.Comparisons.reassociation (P.comparisons a)
local notation "tagged" g:max x:max => Functor.obj (P.tag g) x
local notation "word" => P.fourGenerators g h l r
local notation "imageTag" => P.tag (((g*h)*l)*r)

/-- The pentagon automorphism evaluated on a homogeneous tuple. -/
def wordLoop (i : P.Four g h l r) : (word).obj i ⟶ (word).obj i :=
  (imageTag).preimage ((P.homogeneousGrading a).loop
    (tagged g i.1.1.1) (tagged h i.1.1.2) (tagged l i.1.2) (tagged r i.2)).hom

theorem tag_wordLoop (i : P.Four g h l r) :
    (imageTag).map (P.wordLoop a i) = ((P.homogeneousGrading a).loop
      (tagged g i.1.1.1) (tagged h i.1.1.2) (tagged l i.1.2) (tagged r i.2)).hom :=
  (imageTag).map_preimage _

namespace CompatibleReassociation
variable {P a} (ha : P.CompatibleReassociation a)
include ha

set_option maxHeartbeats 2400000 in
/-- A compatible triple comparison gives a loop commuting with all
generating arrows, including each of the three middle balancings. -/
theorem wordLoop_naturality (i j : P.Four g h l r) (f : (word).obj i ⟶ (word).obj j)
    (hf : (word).arrow i j f) :
    f ≫ P.wordLoop a j = P.wordLoop a i ≫ f := by
  apply (imageTag).map_injective
  rw [Functor.map_comp, Functor.map_comp, tag_wordLoop, tag_wordLoop]
  let D := P.homogeneousGrading a
  cases hf with
  | first i j f hf z =>
    cases hf with
    | first i j f hf y =>
      cases hf with
      | first w w' f _ x =>
        have e := D.loop_naturality ((P.tag g).map f) (𝟙 (tagged h x)) (𝟙 (tagged l y)) (𝟙 (tagged r z))
        erw [P.presentation_map a f (𝟙 x), P.presentation_map a _ (𝟙 y),
          P.presentation_map a _ (𝟙 z)] at e
        exact e
      | second w f =>
        have e := D.loop_naturality (𝟙 (tagged g w)) ((P.tag h).map f) (𝟙 (tagged l y)) (𝟙 (tagged r z))
        erw [P.presentation_map a (𝟙 w) f, P.presentation_map a _ (𝟙 y),
          P.presentation_map a _ (𝟙 z)] at e
        exact e
      | balance w T x =>
        have e := (ha.move T).loop_balance₁ D (tagged g w) (tagged h x) (tagged l y) (tagged r z)
        let b := ((P.product g h).tensor.obj.balance w T x).hom
        dsimp only at e
        erw [P.tag_right a b y, P.tag_right a _ z] at e
        simp only [BalancedGenerators.shift, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
          BalancedGenerators.single, Iso.refl_inv]
        erw [((P.product g h).tensor.obj.first x).map_id, Category.id_comp]
        exact e
    | second i f =>
      obtain ⟨w,x⟩ := i
      have e := D.loop_naturality (𝟙 (tagged g w)) (𝟙 (tagged h x)) ((P.tag l).map f) (𝟙 (tagged r z))
      let u := (P.product g h).tensor.obj.toFunctor.obj (w,x)
      rw [(tensorA).map_id] at e
      erw [P.presentation_map a (𝟙 u) f, P.presentation_map a _ (𝟙 z)] at e
      exact e
    | balance i T y =>
      obtain ⟨w,x⟩ := i
      have e := (ha.move T).loop_balance₂ D (tagged g w) (tagged h x) (tagged l y) (tagged r z)
      let q := ((P.product g h).outer.rightIso w x T).inv
      let u := (P.product g h).tensor.obj.toFunctor.obj (w,x)
      let b := ((P.product (g*h) l).tensor.obj.balance u T y).hom
      dsimp only at e
      erw [P.tag_right a q y, ← (P.tag ((g*h)*l)).map_comp _ b, P.tag_right a _ z] at e
      exact e
  | second i f =>
    obtain ⟨⟨w,x⟩,y⟩ := i
    have e := D.loop_naturality (𝟙 (tagged g w)) (𝟙 (tagged h x)) (𝟙 (tagged l y)) ((P.tag r).map f)
    let u := (P.product g h).tensor.obj.toFunctor.obj (w,x)
    let v := (P.product (g*h) l).tensor.obj.toFunctor.obj (u,y)
    rw [(tensorA).map_id, (tensorA).map_id] at e
    erw [P.presentation_map a (𝟙 v) f] at e
    exact e
  | balance i T z =>
    obtain ⟨⟨w,x⟩,y⟩ := i
    have e := (ha.move T).loop_balance₃ D (tagged g w) (tagged h x) (tagged l y) (tagged r z)
    let u := (P.product g h).tensor.obj.toFunctor.obj (w,x)
    let q := ((P.product (g*h) l).outer.rightIso u y T).inv
    let v := (P.product (g*h) l).tensor.obj.toFunctor.obj (u,y)
    let b := ((P.product ((g*h)*l) r).tensor.obj.balance v T z).hom
    dsimp only at e
    erw [P.tag_right a q z, ← (imageTag).map_comp _ b] at e
    exact e

/-- The outer left action commutes with the loop by the five left-action squares. -/
theorem wordLoop_left (T : B) (i : P.Four g h l r) :
    ((word).leftIso T i).hom ≫ P.wordLoop a ((word).left T i) =
      T ⊴ₗ P.wordLoop a i ≫ ((word).leftIso T i).hom := by
  obtain ⟨⟨⟨w,x⟩,y⟩,z⟩ := i
  apply (imageTag).map_injective
  rw [Functor.map_comp, Functor.map_comp, ← P.translateLeft_tag, tag_wordLoop, tag_wordLoop]
  let u := (P.product g h).tensor.obj.toFunctor.obj (w,x)
  let v := (P.product (g*h) l).tensor.obj.toFunctor.obj (u,y)
  let p := ((P.product g h).outer.leftIso T w x).hom
  let q := ((P.product (g*h) l).outer.leftIso T u y).hom
  let t := ((P.product ((g*h)*l) r).outer.leftIso T v z).hom
  have e := (ha.move T).loop_left (P.homogeneousGrading a)
    (tagged g w) (tagged h x) (tagged l y) (tagged r z)
  dsimp only at e
  erw [P.tag_right a p y, ← (P.tag ((g*h)*l)).map_comp q _, P.tag_right a _ z,
    ← (imageTag).map_comp t _] at e
  simp only [fourGenerators, BalancedGenerators.mul, BalancedGenerators.single, Iso.trans_hom,
    Functor.mapIso_hom, Iso.refl_hom]
  erw [((P.product g h).tensor.obj.first x).map_id, Category.comp_id]
  exact e

end CompatibleReassociation
end CatLib.PicardMultiplication
