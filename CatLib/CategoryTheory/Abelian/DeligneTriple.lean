/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:30:24 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneMultilinear

/-! # Deligne extension on triples and detection on quadruples

These are the two arities needed to construct an associator and verify
the pentagon on the Deligne product.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory Functor
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type*} [Field k]
    {C D P : Type*} [Category* C] [Category* D] [Category* P]
    [Abelian C] [Abelian D] [Abelian P] [Linear k C] [Linear k D] [Linear k P]
    {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    (T : DeligneTensorProduct.{v,u} k C D P)

local notation "J" => T.tensor.obj

/-- Hold the last two arguments fixed. -/
abbrev firstSlice (F : P ⥤ P ⥤ P ⥤ A) (y z : P) :=
  (F ⋙ (evaluation P (P ⥤ A)).obj y) ⋙ (evaluation P A).obj z

/-- Right exactness and linearity in each of three inputs. -/
def IsRightExactTrilinear (F : P ⥤ P ⥤ P ⥤ A) : Prop :=
  (∀ x, IsRightExactBilinear (k := k) (F.obj x)) ∧
    ∀ y z, rightExactLinear k P A (firstSlice F y z)

/-- Restrict the three inputs to exterior objects. -/
abbrev restrict₃ (F : P ⥤ P ⥤ P ⥤ A) :=
  (J) ⋙ F ⋙ ((whiskeringLeft₂ A).obj (J)).obj (J)

section
variable {F G : P ⥤ P ⥤ P ⥤ A}
    (hF : IsRightExactTrilinear (k := k) F) (hG : IsRightExactTrilinear (k := k) G)
    (a : T.restrict₃ F ⟶ T.restrict₃ G)

/-- First extend the two trailing variables. -/
def extendTail : (J) ⋙ F ⟶ (J) ⋙ G where
  app x := T.extend₂Hom (hF.1 _) (hG.1 _) (a.app x)
  naturality x y f := by
    apply T.hom₂_ext (hF.1 _) (hG.1 _)
    intro z w
    simp only [NatTrans.comp_app, extend₂Hom_app_app]
    exact NatTrans.congr_app (NatTrans.congr_app (a.naturality f) z) w

/-- Extend the remaining variable for each pair of trailing objects. -/
def extendHead (y z : P) : firstSlice F y z ⟶ firstSlice G y z :=
  T.extendHom (hF.2 y z) (hG.2 y z)
    (whiskerRight (whiskerRight (T.extendTail hF hG a) ((evaluation P (P ⥤ A)).obj y))
      ((evaluation P A).obj z))

@[simp] theorem extendHead_app (x : C × D) (y z : P) :
    (T.extendHead hF hG a y z).app ((J).obj x) = (((T.extendTail hF hG a).app x).app y).app z :=
  T.extendHom_app _ _ _ x

/-- Extension of a natural transformation from exterior triples. -/
def extend₃Hom : F ⟶ G where
  app x := {
    app y := {
      app z := (T.extendHead hF hG a y z).app x
      naturality := fun {z z'} f => by
        let m (H : P ⥤ P ⥤ P ⥤ A) : firstSlice H y z ⟶ firstSlice H y z' :=
          whiskerLeft (H ⋙ (evaluation P (P ⥤ A)).obj y) ((evaluation P A).map f)
        have eq : m F ≫ T.extendHead hF hG a y z' = T.extendHead hF hG a y z ≫ m G := by
          apply T.hom_ext (hF.2 _ _) (hG.2 _ _)
          intro t
          simp only [NatTrans.comp_app, extendHead_app]
          exact (((T.extendTail hF hG a).app t).app y).naturality f
        exact NatTrans.congr_app eq x }
    naturality := fun {y y'} f => by
      apply NatTrans.ext
      funext z
      let m (H : P ⥤ P ⥤ P ⥤ A) : firstSlice H y z ⟶ firstSlice H y' z :=
        whiskerRight (whiskerLeft H ((evaluation P (P ⥤ A)).map f)) ((evaluation P A).obj z)
      have eq : m F ≫ T.extendHead hF hG a y' z = T.extendHead hF hG a y z ≫ m G := by
        apply T.hom_ext (hF.2 _ _) (hG.2 _ _)
        intro t
        simp only [NatTrans.comp_app, extendHead_app]
        exact NatTrans.congr_app (((T.extendTail hF hG a).app t).naturality f) z
      exact NatTrans.congr_app eq x }
  naturality _ _ f := NatTrans.ext (funext fun y => NatTrans.ext
    (funext fun z => (T.extendHead hF hG a y z).naturality f))

@[simp] theorem extend₃Hom_app (x y z : C × D) :
    (((T.extend₃Hom hF hG a).app ((J).obj x)).app ((J).obj y)).app ((J).obj z) =
      ((a.app x).app y).app z := by
  rw [show (((T.extend₃Hom hF hG a).app ((J).obj x)).app ((J).obj y)).app ((J).obj z) =
    (T.extendHead hF hG a ((J).obj y) ((J).obj z)).app ((J).obj x) from rfl, extendHead_app]
  exact T.extend₂Hom_app_app _ _ _ y z

/-- An isomorphism on exterior triples yields a natural isomorphism on all triples. -/
def extend₃Iso (e : T.restrict₃ F ≅ T.restrict₃ G) : F ≅ G where
  hom := T.extend₃Hom hF hG e.hom
  inv := T.extend₃Hom hG hF e.inv
  hom_inv_id := T.hom₃_ext hF.1 hF.1 hF.2 hF.2 (fun _ _ _ => by simp)
  inv_hom_id := T.hom₃_ext hG.1 hG.1 hG.2 hG.2 (fun _ _ _ => by simp)
end

/-- Right exactness and linearity in all four inputs. -/
def IsRightExactQuadrilinear (F : P ⥤ P ⥤ P ⥤ P ⥤ A) : Prop :=
  (∀ x, IsRightExactTrilinear (k := k) (F.obj x)) ∧
    ∀ y z w, rightExactLinear k P A (firstSlice (F ⋙ (evaluation P (P ⥤ P ⥤ A)).obj y) z w)

/-- The two paths of a diagram of quadrifunctors can be compared on exterior quadruples. -/
theorem hom₄_ext {F G : P ⥤ P ⥤ P ⥤ P ⥤ A}
    (hF : IsRightExactQuadrilinear (k := k) F) (hG : IsRightExactQuadrilinear (k := k) G)
    {a b : F ⟶ G} (eq : ∀ x y z w,
      (((a.app ((J).obj x)).app ((J).obj y)).app ((J).obj z)).app ((J).obj w) =
      (((b.app ((J).obj x)).app ((J).obj y)).app ((J).obj z)).app ((J).obj w)) : a = b := by
  apply NatTrans.ext
  funext x
  apply T.hom₃_ext (hF.1 x).1 (hG.1 x).1 (hF.1 x).2 (hG.1 x).2
  intro y z w
  let ev := ((evaluation P (P ⥤ P ⥤ A)).obj ((J).obj y) ⋙
    (evaluation P (P ⥤ A)).obj ((J).obj z)) ⋙ (evaluation P A).obj ((J).obj w)
  have h : whiskerRight a ev = whiskerRight b ev :=
    T.hom_ext (hF.2 _ _ _) (hG.2 _ _ _) (fun t => eq t y z w)
  exact NatTrans.congr_app h x

end CatLib.DeligneTensorProduct
