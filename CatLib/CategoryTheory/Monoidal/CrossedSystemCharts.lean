/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:22:44 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossedSystemHomogeneous

/-! # Tracking reassociation through the degree identifications -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem.PreData
open CategoryTheory MonoidalCategory OrthogonalSum Category
open scoped Classical Prod
set_option maxHeartbeats 800000
variable {k G D : Type*} [Field k] [Group G] [Category* D] [MonoidalCategory D]
    [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
variable (S : PreData k G D)
set_option backward.isDefEq.respectTransparency false

structure Chart (X : S.Pairs) (g : G) (V : D) where
  iso : X ≅ (S.tag g).obj V

def basic (X : S.Pairs) : S.Chart X X.degree X.obj := ⟨Iso.refl _⟩

namespace Chart
variable {S} {X Y Z X' Y' : S.Pairs} {g h l m n i : G} {A B C A' B' : D}

def mul (x : S.Chart X g A) (y : S.Chart Y h B) (p : g*h = m) :
    S.Chart (S.products.obj X Y) m (S.data.mul g h A B) :=
  ⟨S.products.total.mapIso (x.iso.prod y.iso) ≪≫ S.tagIso p (Iso.refl _)⟩

def Tracks (x : S.Chart X g A) (x' : S.Chart X' g A') (f : X ⟶ X') (u : A ⟶ A') : Prop :=
  f ≫ x'.iso.hom = x.iso.hom ≫ (S.tag g).map u

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
theorem identity (x : S.Chart X g A) : x.Tracks x (𝟙 X) (𝟙 A) := by simp [Tracks]

namespace Tracks
variable {x : S.Chart X g A} {x' : S.Chart X' g A'} {y : S.Chart Y h B} {y' : S.Chart Y' h B'}
    {f : X ⟶ X'} {r : Y ⟶ Y'} {u : A ⟶ A'} {v : B ⟶ B'}

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
theorem comp {z : S.Chart Z g C} {f' : X' ⟶ Z} {u' : A' ⟶ C}
    (a : x.Tracks x' f u) (b : x'.Tracks z f' u') :
    x.Tracks z (f ≫ f') (u ≫ u') := by
  unfold Tracks at *
  rw [assoc,b,← assoc,a,assoc,Functor.map_comp]

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
theorem equal {f' : X ⟶ X'} {u' : A ⟶ A'}
    (a : x.Tracks x' f u) (b : x.Tracks x' f' u') (e : u = u') : f = f' := by
  subst u'
  exact (cancel_mono x'.iso.hom).mp (Eq.trans a (Eq.symm b))

theorem tensor (a : x.Tracks x' f u) (b : y.Tracks y' r v) (p : g*h = m) :
    (x.mul y p).Tracks (x'.mul y' p) (S.products.map f r) (S.data.mulMap g h u v) := by
  subst m
  unfold Tracks at *
  change S.products.map f r ≫ S.products.map x'.iso.hom y'.iso.hom ≫ (S.tag _).map (𝟙 _) =
    (S.products.map x.iso.hom y.iso.hom ≫ (S.tag _).map (𝟙 _)) ≫ _
  erw [CategoryTheory.Functor.map_id,comp_id,comp_id,S.products.map_comp,a,b,← S.products.map_comp,S.products_map]

end Tracks

theorem edge (x : S.Chart X g A) (y : S.Chart Y h B) (z : S.Chart Z l C)
    (p : g*h = m) (q : h*l = n) (d : m*l = i) (e : g*n = i) :
    (x.mul (y.mul z q) e).Tracks ((x.mul y p).mul z d)
      (S.app X Y Z).hom (S.data.reassociate l p q A B C).hom := by
  subst m n i
  have rflmul {W T : S.Pairs} {a b : G} {V U : D} (w : S.Chart W a V) (t : S.Chart T b U) :
      (w.mul t rfl).iso.hom = S.products.map w.iso.hom t.iso.hom := by
    change _ ≫ (S.tag (a*b)).map (𝟙 _) = _
    erw [CategoryTheory.Functor.map_id,comp_id]
    rfl
  unfold Tracks
  rw [rflmul,rflmul]
  change _ = (S.products.map x.iso.hom (y.mul z rfl).iso.hom ≫
    (S.tagIso e (Iso.refl _)).hom) ≫ _
  rw [rflmul,assoc]
  have nat := S.comparisons.naturality x.iso.hom y.iso.hom z.iso.hom
  change _ ≫ (S.app _ _ _).inv = (S.app X Y Z).inv ≫ _ at nat
  rw [Iso.comp_inv_eq,assoc,Iso.eq_inv_comp] at nat
  erw [nat]
  congr 1
  apply S.erase.map_injective
  rw [Functor.map_comp]
  exact (congrArg Iso.hom (S.erase_app g h l A B C)).trans
    (by erw [S.erase_tag,show S.erase.map (S.tagIso e (Iso.refl _)).hom = 𝟙 _ from
          congrArg Iso.hom (S.erase_tagIso e (Iso.refl _)),id_comp])

end Chart


end CatLib.CrossedSystem.PreData

namespace CatLib.CrossedSystem.LinearData
open CategoryTheory MonoidalCategory OrthogonalSum Category
open scoped Classical Prod
set_option maxHeartbeats 800000
variable {k G D : Type*} [Field k] [Group G] [Category* D] [MonoidalCategory D]
    [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
variable (S : LinearData k G D)
set_option backward.isDefEq.respectTransparency false

theorem inverse_pentagon (X Y Z V : S.Pairs) :
    S.reassoc.left X (S.app Y Z V).hom ≫
        (S.app X (S.products.obj Y Z) V).hom ≫ S.reassoc.right (S.app X Y Z).hom V =
      (S.app X Y (S.products.obj Z V)).hom ≫ (S.app (S.products.obj X Y) Z V).hom := by
  let x := S.basic X
  let y := S.basic Y
  let z := S.basic Z
  let v := S.basic V
  let g := X.degree
  let h := Y.degree
  let l := Z.degree
  let b := V.degree
  have d := mul_assoc g h l
  have w := mul_assoc h l b
  have r : (g*(h*l))*b = g*(h*(l*b)) := by simp only [mul_assoc]
  have s := mul_assoc g h (l*b)
  have a₁ := x.identity.tensor (y.edge z v rfl rfl w rfl) rfl
  have a₂ := x.edge (y.mul z rfl) v rfl w r rfl
  have a₃ := (x.edge y z rfl rfl d rfl).tensor v.identity r
  have b₁ := x.edge y (z.mul v rfl) rfl rfl s rfl
  have b₂ := (x.mul y rfl).edge z v d rfl r s
  apply (a₁.comp (a₂.comp a₃)).equal (b₁.comp b₂)
  have eq := S.coherent.pentagon_pairs b (rfl : g*h = g*h) (rfl : h*l = h*l)
    (rfl : l*b = l*b) d rfl w rfl X.obj Y.obj Z.obj V.obj
  simp only [mulMap,CategoryTheory.Functor.map_id,id_tensorHom,tensorHom_id]
  exact eq

theorem pentagon (V : S.Pairs) : S.reassoc.PentagonAt V := by
  intro X Y Z
  let a := (S.reassoc.tensorLeft X).mapIso (S.app Y Z V)
  let b := S.app X (S.products.obj Y Z) V
  let c := (S.reassoc.tensorRight V).mapIso (S.app X Y Z)
  let d := S.app X Y (S.products.obj Z V)
  let e := S.app (S.products.obj X Y) Z V
  have eq : a ≪≫ b ≪≫ c = d ≪≫ e := Iso.ext (S.inverse_pentagon X Y Z V)
  have h := congrArg Iso.inv eq
  rw [Iso.trans_inv,Iso.trans_inv,Iso.trans_inv,assoc] at h
  exact h

end CatLib.CrossedSystem.LinearData
