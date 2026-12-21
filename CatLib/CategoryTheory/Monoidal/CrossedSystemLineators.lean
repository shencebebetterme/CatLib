/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:08:40 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossedSystemOperators

/-! # Right module functor comparisons on the homogeneous pieces -/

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

def preIso (V : D) (X Y : S.Pairs) :
    (S.prepend V).obj (S.products.obj X Y) ≅ S.products.obj ((S.prepend V).obj X) Y :=
  (S.tag (X.degree*Y.degree)).mapIso
    (α_ V X.obj ((S.data.R X.degree Y.degree).obj Y.obj)).symm

def actIso (g : G) (X Y : S.Pairs) :
    (S.shift g).obj (S.products.obj X Y) ≅ S.products.obj ((S.shift g).obj X) Y :=
  S.tagIso (mul_assoc g X.degree Y.degree).symm
    (S.data.move Y.degree (g := g) (h := X.degree) rfl rfl X.obj Y.obj)

theorem pre_nat (V : D) {X X' Y Y' : S.Part} (f : X ⟶ X') (r : Y ⟶ Y') :
    (S.prepend V).map (S.products.map f r) ≫ (S.preIso V X' Y').hom =
      (S.preIso V X Y).hom ≫ S.products.map ((S.prepend V).map f) r := by
  apply S.right_nat
  intro g h A B C E a b
  have w {A B : D} (g : G) (u : A ⟶ B) :
      (S.prepend V).map ((S.tag g).map u) = (S.tag g).map (V ◁ u) := fold_map _ _
  erw [w,w,S.products_map g h (V ◁ a) b]
  change _ ≫ (S.tag (g*h)).map (α_ V B _).inv =
    (S.tag (g*h)).map (α_ V A _).inv ≫ _
  rw [← Functor.map_comp,← Functor.map_comp]
  exact congrArg (S.tag (g*h)).map
    (by simpa using associator_inv_naturality (𝟙 V) a ((S.data.R g h).map b))

theorem act_nat (g : G) {X X' Y Y' : S.Part} (f : X ⟶ X') (r : Y ⟶ Y') :
    (S.shift g).map (S.products.map f r) ≫ (S.actIso g X' Y').hom =
      (S.actIso g X Y).hom ≫ S.products.map ((S.shift g).map f) r := by
  apply S.right_nat
  intro h l A B C E a b
  have w {A B : D} (h : G) (u : A ⟶ B) :
      (S.shift g).map ((S.tag h).map u) = (S.tag (g*h)).map ((S.data.R g h).map u) :=
    fold_map _ _
  erw [w,w,S.products_map (g*h) l ((S.data.R g h).map a) b]
  exact S.tag_square (mul_assoc g h l).symm _ _ _ _ (S.coherent.move_natural l rfl rfl a b)

namespace Chart
open PreData.Chart
variable {S} {X Y Z : S.Pairs} {g h l m n i : G} {A B C : D}

theorem _root_.CatLib.CrossedSystem.PreData.Chart.mul_hom (x : S.Chart X h A) (y : S.Chart Y l B) :
    (x.mul y rfl).iso.hom = S.products.map x.iso.hom y.iso.hom := by
  change _ ≫ (S.tag _).map (𝟙 _) = _
  erw [CategoryTheory.Functor.map_id,comp_id]
  rfl

omit [MonoidalLinear k D] in
theorem _root_.CatLib.CrossedSystem.PreData.Chart.act_hom (x : S.Chart X h A) (g : G) :
    (x.act (g := g) rfl).iso.hom = (S.shift g).map x.iso.hom := by
  change _ ≫ (S.tag _).map (𝟙 _) = _
  erw [CategoryTheory.Functor.map_id,comp_id]
  rfl

theorem _root_.CatLib.CrossedSystem.PreData.Chart.pre_edge (x : S.Chart X h A) (y : S.Chart Y l B) (q : h*l = n) (V : D) :
    ((x.mul y q).pre V).Tracks ((x.pre V).mul y q) (S.preIso V X Y).hom
      (α_ V A ((S.data.R h l).obj B)).inv := by
  subst n
  unfold Tracks
  rw [mul_hom]
  change _ ≫ S.products.map ((S.prepend V).map x.iso.hom) y.iso.hom =
    (S.prepend V).map (x.mul y rfl).iso.hom ≫ _
  rw [mul_hom]
  exact (S.pre_nat V x.iso.hom y.iso.hom).symm

theorem _root_.CatLib.CrossedSystem.PreData.Chart.act_edge (x : S.Chart X h A) (y : S.Chart Y l B)
    (p : g*h = m) (q : h*l = n) (d : m*l = i) (e : g*n = i) :
    ((x.mul y q).act e).Tracks ((x.act p).mul y d) (S.actIso g X Y).hom
      (S.data.move l p q A B).hom := by
  subst m n e
  unfold Tracks
  rw [act_hom,mul_hom]
  change _ ≫ S.products.map (x.act (g := g) rfl).iso.hom y.iso.hom ≫
    (S.tagIso d (Iso.refl _)).hom = _
  erw [act_hom,← assoc,← S.act_nat g x.iso.hom y.iso.hom,assoc]
  congr 1
  apply S.erase.map_injective
  rw [Functor.map_comp]
  erw [S.erase_tag,show S.erase.map (S.tagIso d (Iso.refl _)).hom = 𝟙 _ from
    congrArg Iso.hom (S.erase_tagIso d (Iso.refl _)),comp_id]
  exact congrArg Iso.hom (S.erase_tagIso d.symm _)

end Chart

end CatLib.CrossedSystem.LinearData
