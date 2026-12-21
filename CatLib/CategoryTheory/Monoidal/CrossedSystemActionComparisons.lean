/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:14:23 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossedSystemNeutralAction

/-! # Crossing and multiplying line actions on homogeneous pairs -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem.LinearData
open CategoryTheory MonoidalCategory OrthogonalSum Category
open scoped Classical Prod
set_option maxHeartbeats 1200000
variable {k G D : Type*} [Field k] [Group G] [Category* D] [MonoidalCategory D]
    [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
variable (S : LinearData k G D)
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

def crossNat (g : G) (V : D) :
    S.prepend V ⋙ S.shift g ≅ S.shift g ⋙ S.prepend ((S.data.twist g).obj V) :=
  NatIso.ofComponents (fun X =>
    (S.tag (g*X.degree)).mapIso ((S.data.translation g X.degree).δ V X.obj)) (by
      apply S.natural_by_degree
      intro h A B f
      rw [Functor.comp_map,Functor.comp_map,prepend_map,shift_map,shift_map,prepend_map]
      change _ ≫ (S.tag (g*h)).map ((S.data.translation g h).δ V B).hom =
        (S.tag (g*h)).map ((S.data.translation g h).δ V A).hom ≫ _
      rw [← Functor.map_comp,← Functor.map_comp]
      exact congrArg (S.tag (g*h)).map ((S.data.translation g h).natR V f))

def productNat (g h : G) :
    S.shift h ⋙ S.shift g ≅ S.shift (g*h) ⋙ S.prepend (S.data.factor g h) :=
  NatIso.ofComponents (fun X => S.tagIso (mul_assoc g h X.degree).symm
    (S.data.compose X.degree (g := g) (h := h) rfl rfl X.obj)) (by
      apply S.natural_by_degree
      intro l A B f
      rw [Functor.comp_map,Functor.comp_map,shift_map,shift_map,shift_map,prepend_map]
      exact S.tag_square (mul_assoc g h l).symm _ _ _ _ (S.coherent.compose_natural l rfl rfl f))

namespace Chart
open PreData.Chart
variable {S} {X : S.Pairs} {g h l m n i : G} {A : D}

omit [MonoidalLinear k D] in
theorem _root_.CatLib.CrossedSystem.PreData.Chart.cross_edge (x : S.Chart X h A) (p : g*h = m) (V : D) :
    ((x.pre V).act p).Tracks ((x.act p).pre ((S.data.twist g).obj V))
      ((S.crossNat g V).hom.app X) ((S.data.translation g h).δ V A).hom := by
  subst m
  unfold Tracks
  rw [act_hom]
  change _ ≫ (S.prepend _).map (x.act (g := g) rfl).iso.hom = _
  rw [act_hom]
  exact ((S.crossNat g V).hom.naturality x.iso.hom).symm

omit [MonoidalLinear k D] in
theorem _root_.CatLib.CrossedSystem.PreData.Chart.product_edge (x : S.Chart X l A) (g : G) (q : h*l = n)
    (d : (g*h)*l = i) (e : g*n = i) :
    ((x.act q).act e).Tracks ((x.act d).pre (S.data.factor g h))
      ((S.productNat g h).hom.app X) (S.data.compose l rfl q A).hom := by
  subst n i
  unfold Tracks
  change _ ≫ (S.prepend _).map (x.act (g := g*h) rfl).iso.hom =
    ((S.shift g).map (x.act (g := h) rfl).iso.hom ≫ (S.tagIso e (Iso.refl _)).hom) ≫ _
  rw [act_hom,act_hom,assoc]
  erw [← (S.productNat g h).hom.naturality x.iso.hom]
  congr 1
  apply S.erase.map_injective
  rw [Functor.map_comp]
  erw [S.erase_tag,show S.erase.map (S.tagIso e (Iso.refl _)).hom = 𝟙 _ from
    congrArg Iso.hom (S.erase_tagIso e (Iso.refl _)),id_comp]
  exact congrArg Iso.hom (S.erase_tagIso e _)

end Chart


open FactorSquare FactorTranslation

theorem cross_compat (g : G) (V : D) (X Y : S.Pairs) :
    (S.crossNat g V).hom.app (S.products.obj X Y) ≫
      ((S.prepend ((S.data.twist g).obj V)).map (S.actIso g X Y).hom ≫
        (S.preIso _ ((S.shift g).obj X) Y).hom) =
    ((S.shift g).map (S.preIso V X Y).hom ≫ (S.actIso g ((S.prepend V).obj X) Y).hom) ≫
      S.products.map ((S.crossNat g V).hom.app X) (𝟙 Y) := by
  let x := S.basic X
  let y := S.basic Y
  have q := mul_assoc g X.degree Y.degree
  have a := (x.mul y rfl).cross_edge (g := g) rfl V
  have b := (x.act_edge y rfl rfl q rfl).pre ((S.data.twist g).obj V)
  have c := (x.act (g := g) rfl).pre_edge y q ((S.data.twist g).obj V)
  have d := (x.pre_edge y rfl V).act (g := g) rfl
  have e := (x.pre V).act_edge y rfl rfl q rfl
  have f := (x.cross_edge (g := g) rfl V).tensor y.identity q
  apply (a.comp (b.comp c)).equal ((d.comp e).comp f)
  simp only [mulMap,CategoryTheory.Functor.map_id,tensorHom_id]
  let R := S.data.translation g (X.degree*Y.degree)
  let B := (S.data.R X.degree Y.degree).obj Y.obj
  let t := S.data.compose Y.degree (g := g) (h := X.degree) rfl rfl Y.obj
  have w := R.assoc_inv V X.obj B
  have z := split_left (x := R.run.mapIso (α_ V X.obj B).symm ≪≫ R.δ (V ⊗ X.obj) B)
    (x' := split (R.δ V (X.obj ⊗ B)) (R.δ X.obj B)) t (S.data.psi g V X.obj).hom
    (by simpa only [Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,assoc] using! w)
  refine Eq.trans (split_assoc (R.δ V (X.obj ⊗ B)) (R.δ X.obj B) t).symm ?_
  rw [← z,assoc,← comp_whiskerRight]
  simp only [move,split,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,whiskerLeftIso_hom,assoc]
  rfl

theorem product_compat (g h : G) (X Y : S.Pairs) :
    (S.productNat g h).hom.app (S.products.obj X Y) ≫
      ((S.prepend (S.data.factor g h)).map (S.actIso (g*h) X Y).hom ≫
        (S.preIso _ ((S.shift (g*h)).obj X) Y).hom) =
    ((S.shift g).map (S.actIso h X Y).hom ≫ (S.actIso g ((S.shift h).obj X) Y).hom) ≫
      S.products.map ((S.productNat g h).hom.app X) (𝟙 Y) := by
  let x := S.basic X
  let y := S.basic Y
  let l := X.degree
  let b := Y.degree
  have d := mul_assoc g h l
  have v := mul_assoc h l b
  have r : (g*(h*l))*b = g*(h*(l*b)) := by simp only [mul_assoc]
  have s := mul_assoc g h (l*b)
  have a := (x.mul y rfl).product_edge g (h := h) rfl s rfl
  have c := (x.act_edge y d rfl r s).pre (S.data.factor g h)
  have u := (x.act d).pre_edge y r (S.data.factor g h)
  have e := (x.act_edge y rfl rfl v rfl).act (g := g) rfl
  have f := (x.act (g := h) rfl).act_edge y rfl v r rfl
  have t := (x.product_edge g (h := h) rfl d rfl).tensor y.identity r
  apply (a.comp (c.comp u)).equal ((e.comp f).comp t)
  simp only [mulMap,CategoryTheory.Functor.map_id,tensorHom_id,assoc]
  exact (S.coherent.move_pentagon b (rfl : g*h = g*h) rfl rfl d rfl v rfl X.obj Y.obj).symm

def crossOp (g : G) (V : D) :
    S.neutralOp ((S.data.twist g).obj V) ⊗ S.lineOp g ≅ S.lineOp g ⊗ S.neutralOp V :=
  (RightTranslation.iso (S.crossNat g V) (S.cross_compat g V)).symm

def productOp (g h : G) :
    S.neutralOp (S.data.factor g h) ⊗ S.lineOp (g*h) ≅ S.lineOp g ⊗ S.lineOp h :=
  (RightTranslation.iso (S.productNat g h) (S.product_compat g h)).symm


theorem tag_invertible (g : G) {X : D} (hx : IsTensorInvertible X) :
    IsTensorInvertible (show S.Part from (S.tag g).obj X) := by
  let A : S.Part := (S.tag g).obj X
  let F := S.data.R g g⁻¹ ⋙ tensorLeft X
  let := hx.isEquivalence_tensorLeft
  let B : S.Part := (S.tag g⁻¹).obj (F.objPreimage S.unitObj)
  let e : A ⊗ B ≅ 𝟙_ S.Part := S.tagIso (mul_inv_cancel g) (F.objObjPreimageIso S.unitObj)
  let w : (tensorLeft A).FullyFaithful := S.left_fullyFaithful g hx
  exact ⟨B,⟨e⟩,⟨w.preimageIso ((α_ A B A).symm ≪≫ whiskerRightIso e A ≪≫ λ_ A ≪≫ (ρ_ A).symm)⟩⟩

theorem line_invertible (g : G) : IsTensorInvertible (S.lineOp g) :=
  (isTensorInvertible_map_iff (RightTranslation.eval S.Part) _).mp
    (S.tag_invertible (g*1) (S.translated_inv g 1 S.unit_invertible))

end CatLib.CrossedSystem.LinearData
