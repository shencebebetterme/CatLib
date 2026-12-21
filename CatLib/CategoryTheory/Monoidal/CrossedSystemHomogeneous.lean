/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:19:37 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossedSystemNaturality
public import CatLib.TensorCategory.Extension.OrthogonalGrading
public import CatLib.CategoryTheory.Linear.OrthogonalFunctor
public import CatLib.CategoryTheory.Monoidal.ReassociationUnit

/-! # Homogeneous multiplication and associativity for a linear crossed system -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem
open CategoryTheory MonoidalCategory OrthogonalSum Category
open scoped Classical Prod
set_option maxHeartbeats 800000
variable {k G D : Type*} [Field k] [Group G] [Category* D] [MonoidalCategory D]
    [Preadditive D] [Linear k D]
set_option backward.isDefEq.respectTransparency false

/-- A crossed system before imposing the pentagon with linear translations. -/
structure PreData (k G D : Type*) [Field k] [Group G] [Category* D] [MonoidalCategory D]
    [Preadditive D] [Linear k D] where
  data : CrossedSystem G D
  compatible : data.Compatible
  [add (g : G) : (data.twist g).Additive]
  [linear (g : G) : (data.twist g).Linear k]

namespace PreData
attribute [instance] add linear
variable (S : PreData k G D)

abbrev Pairs (_ : PreData k G D) := OrthogonalSum (fun _ : G => D)
abbrev tag (g : G) : D ⥤ S.Pairs := OrthogonalSum.inclusion (fun _ : G => D) g
abbrev erase : S.Pairs ⥤ D := OrthogonalSum.fold (D := fun _ : G => D) (fun _ => 𝟭 D)

@[simp] theorem erase_tag (g : G) {X Y : D} (f : X ⟶ Y) :
    S.erase.map ((S.tag g).map f) = f := OrthogonalSum.fold_map _ _

def tagIso {g h : G} (p : g = h) {X Y : D} (e : X ≅ Y) :
    (S.tag g).obj X ≅ (S.tag h).obj Y := by subst h; exact (S.tag g).mapIso e

theorem erase_tagIso {g h : G} (p : g = h) {X Y : D} (e : X ≅ Y) :
    S.erase.mapIso (S.tagIso p e) = e := by
  subst h
  exact Iso.ext (S.erase_tag g e.hom)

def binary (g h : G) : D × D ⥤ D where
  obj X := S.data.mul g h X.1 X.2
  map f := S.data.mulMap g h f.1 f.2
  map_id X := by simp [mulMap]
  map_comp f r := by
    change S.data.mulMap g h (f.1 ≫ r.1) (f.2 ≫ r.2) = _
    simp only [mulMap,Functor.map_comp,tensorHom_comp_tensorHom]

variable [MonoidalPreadditive D] [MonoidalLinear k D]

instance translation_add (g h : G) : (S.data.R g h).Additive :=
  inferInstanceAs (S.data.twist g ⋙ tensorRight (S.data.factor g h)).Additive
instance translation_linear (g h : G) : (S.data.R g h).Linear k :=
  inferInstanceAs ((S.data.twist g ⋙ tensorRight (S.data.factor g h)).Linear k)

def products : Products k (fun _ : G => D) S.Pairs where
  functor g h := S.binary g h ⋙ S.tag (g*h)
  addLeft g h Y := by
    constructor
    intro X Z f r
    change (S.tag (g*h)).map ((f + r) ⊗ₘ (S.data.R g h).map (𝟙 Y)) =
      (S.tag (g*h)).map ((f) ⊗ₘ (S.data.R g h).map (𝟙 Y)) + (S.tag (g*h)).map ((r) ⊗ₘ (S.data.R g h).map (𝟙 Y))
    simp
  addRight g h X := by
    constructor
    intro Y Z f r
    change (S.tag (g*h)).map (𝟙 X ⊗ₘ (S.data.R g h).map (f + r)) =
      (S.tag (g*h)).map (𝟙 X ⊗ₘ (S.data.R g h).map (f)) + (S.tag (g*h)).map (𝟙 X ⊗ₘ (S.data.R g h).map (r))
    simp
  linLeft g h Y := by
    constructor
    intro X Z f a
    change (S.tag (g*h)).map ((a • f) ⊗ₘ (S.data.R g h).map (𝟙 Y)) =
      a • (S.tag (g*h)).map ((f) ⊗ₘ (S.data.R g h).map (𝟙 Y))
    simp
  linRight g h X := by
    constructor
    intro Y Z f a
    change (S.tag (g*h)).map (𝟙 X ⊗ₘ (S.data.R g h).map (a • f)) =
      a • (S.tag (g*h)).map (𝟙 X ⊗ₘ (S.data.R g h).map (f))
    simp

theorem products_map (g h : G) {X X' Y Y' : D} (f : X ⟶ X') (r : Y ⟶ Y') :
    S.products.map ((S.tag g).map f) ((S.tag h).map r) =
      (S.tag (g*h)).map (S.data.mulMap g h f r) := S.products.map_single f r

def app (X Y Z : S.Pairs) :
    S.products.obj X (S.products.obj Y Z) ≅ S.products.obj (S.products.obj X Y) Z :=
  S.tagIso (mul_assoc X.degree Y.degree Z.degree).symm
    (S.data.reassociate Z.degree (g := X.degree) (h := Y.degree) rfl rfl X.obj Y.obj Z.obj)

theorem erase_app (g h l : G) (X Y Z : D) :
    S.erase.mapIso (S.app ((S.tag g).obj X) ((S.tag h).obj Y) ((S.tag l).obj Z)) =
      S.data.reassociate l (g := g) (h := h) rfl rfl X Y Z :=
  S.erase_tagIso (mul_assoc g h l).symm _

def comparisons : S.products.Comparisons where
  app X Y Z := (S.app X Y Z).symm
  natural {g h l x x' y y' z z'} f u v := by
    change S.products.map ((S.tag (g*h)).map (S.data.mulMap g h f u)) ((S.tag l).map v) ≫
        (S.app ((S.tag g).obj x') ((S.tag h).obj y') ((S.tag l).obj z')).inv =
      (S.app ((S.tag g).obj x) ((S.tag h).obj y) ((S.tag l).obj z)).inv ≫
        S.products.map ((S.tag g).map f) ((S.tag (h*l)).map (S.data.mulMap h l u v))
    erw [S.products_map (g*h) l (S.data.mulMap g h f u) v,
      S.products_map g (h*l) f (S.data.mulMap h l u v),Iso.comp_inv_eq,assoc,Iso.eq_inv_comp]
    apply S.erase.map_injective
    erw [Functor.map_comp,Functor.map_comp,S.erase_tag,S.erase_tag]
    have a := congrArg Iso.hom (S.erase_app g h l x y z)
    have b := congrArg Iso.hom (S.erase_app g h l x' y' z')
    simp only [Functor.mapIso_hom] at a b
    rw [a,b]
    exact (S.compatible.reassociate_natural l rfl rfl f u v).symm

abbrev reassoc := S.comparisons.reassociation

theorem iso (X Y Z : S.Pairs) : IsIso (S.reassoc.α X Y Z) :=
  (S.app X Y Z).isIso_inv

end PreData

/-- A coherent crossed system with linear translations. -/
structure LinearData (k G D : Type*) [Field k] [Group G] [Category* D] [MonoidalCategory D]
    [Preadditive D] [Linear k D] extends PreData k G D where
  coherent : data.Coherent

end CatLib.CrossedSystem
