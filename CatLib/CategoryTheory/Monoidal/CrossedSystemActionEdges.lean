/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:16:39 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossedSystemActionComparisons
public import CatLib.CategoryTheory.Monoidal.CrossedSystemImage

/-! # Tracking the images of the defining maps of a crossed system -/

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
open FactorTrees FactorImage Functor.OplaxMonoidal


section
variable {H : Type*} [Category* H] [MonoidalCategory H] {A B C : RightTranslation H}

theorem comp_at (f : A ⟶ B) (r : B ⟶ C) (X : H) :
    (f ≫ r).app.app X = f.app.app X ≫ r.app.app X := rfl

theorem left_at (A : RightTranslation H) (f : B ⟶ C) (X : H) :
    (A ◁ f).app.app X = A.run.map (f.app.app X) := rfl

theorem right_at (f : A ⟶ B) (C : RightTranslation H) (X : H) :
    (f ▷ C).app.app X = f.app.app (C.run.obj X) := rfl

theorem assoc_at (A B C : RightTranslation H) (X : H) :
    (α_ A B C).hom.app.app X = 𝟙 (A.run.obj (B.run.obj (C.run.obj X))) := rfl

theorem inv_at (A B C : RightTranslation H) (X : H) :
    (α_ A B C).inv.app.app X = 𝟙 (A.run.obj (B.run.obj (C.run.obj X))) := rfl

end

namespace Chart
open PreData.Chart
variable {S} {X : S.Pairs} {g h l m n i : G} {A : D}

theorem _root_.CatLib.CrossedSystem.PreData.Chart.map_edge (x : S.Chart X h A) {V W : D} (f : V ⟶ W) :
    (x.pre V).Tracks (x.pre W) ((S.neutralAction.map f).app.app X) (f ▷ A) := by
  unfold Tracks
  exact ((S.preMap f).app.naturality x.iso.hom).symm

theorem _root_.CatLib.CrossedSystem.PreData.Chart.tensor_edge (x : S.Chart X h A) (V W : D) :
    (x.pre (V ⊗ W)).Tracks ((x.pre W).pre V)
      ((Functor.OplaxMonoidal.δ S.neutralAction V W).app.app X) (α_ V W A).hom := by
  unfold Tracks
  exact ((S.preTensor V W).hom.app.naturality x.iso.hom).symm

theorem _root_.CatLib.CrossedSystem.PreData.Chart.inv_tensor_edge (x : S.Chart X h A) (V W : D) :
    ((x.pre W).pre V).Tracks (x.pre (V ⊗ W))
      ((S.preTensor V W).inv.app.app X) (α_ V W A).inv := by
  unfold Tracks
  exact ((S.preTensor V W).inv.app.naturality x.iso.hom).symm

theorem _root_.CatLib.CrossedSystem.PreData.Chart.product_at_edge (x : S.Chart X l A) (p : g*h = m) (q : h*l = n)
    (d : m*l = i) (e : g*n = i) :
    ((x.act q).act e).Tracks ((x.act d).pre (S.data.factor g h))
      ((whiskerLeftIso _ (eqToIso (congrArg S.lineOp p.symm)) ≪≫
        S.productOp g h).inv.app.app X) (S.data.compose l p q A).hom := by
  subst m
  simp only [eqToIso_refl,Iso.trans_inv,Iso.refl_inv,whiskerLeftIso_inv,whiskerLeft_id,comp_id]
  exact x.product_edge g q d e

end Chart

theorem action_natural (g : G) {V W : D} (f : V ⟶ W) :
    S.neutralAction.map ((S.data.twist g).map f) ▷ S.lineOp g ≫ (S.crossOp g W).hom =
      (S.crossOp g V).hom ≫ S.lineOp g ◁ S.neutralAction.map f := by
  rw [← Iso.inv_comp_eq,← assoc,← Iso.eq_comp_inv]
  apply RightTranslation.ext
  intro X
  let x := S.basic X
  have a := x.cross_edge (g := g) rfl V
  have b := (x.act (g := g) rfl).map_edge ((S.data.twist g).map f)
  have c := (x.map_edge f).act (g := g) rfl
  have d := x.cross_edge (g := g) rfl W
  exact (a.comp b).equal (c.comp d) ((S.data.translation g (S.degree X)).natL f _).symm


set_option maxHeartbeats 210000 in
theorem action_tensor (g : G) (V W : D) :
    (S.crossOp g (V ⊗ W)).hom ≫ S.lineOp g ◁ Functor.OplaxMonoidal.δ S.neutralAction V W =
      (S.neutralAction.map (S.data.psi g V W).hom ≫ Functor.OplaxMonoidal.δ S.neutralAction _ _) ▷
        S.lineOp g ≫ (stack (S.crossOp g V) (S.crossOp g W)).hom := by
  rw [← Iso.eq_inv_comp,← assoc,← Iso.comp_inv_eq]
  simp only [stack,FactorTrees.insert,Iso.trans_inv,Iso.symm_inv,Iso.refl_inv,
    whiskerLeftIso_inv,whiskerRightIso_inv,whiskerLeft_id,comp_whiskerRight,assoc]
  apply RightTranslation.ext
  intro X
  let x := S.basic X
  let y := x.act (g := g) rfl
  have a := (x.tensor_edge V W).act (g := g) rfl
  have b := (x.pre W).cross_edge (g := g) rfl V
  have c := (x.cross_edge (g := g) rfl W).pre ((S.data.twist g).obj V)
  have d := x.cross_edge (g := g) rfl (V ⊗ W)
  have e := y.map_edge (S.data.psi g V W).hom
  have t := y.tensor_edge ((S.data.twist g).obj V) ((S.data.twist g).obj W)
  simp only [comp_at,left_at,right_at,assoc_at,inv_at]
  erw [id_comp,id_comp,id_comp,comp_id]
  exact (a.comp (b.comp c)).equal (d.comp (e.comp t))
    ((S.data.translation g (S.degree X)).assocMap V W _).symm

theorem pair_at {U V : D} {L M N : RightTranslation S.Part}
    (a : S.neutralAction.obj U ⊗ M ≅ L) (b : S.neutralAction.obj V ⊗ N ≅ M) (X : S.Part) :
    (pair S.neutralAction a b).inv.app.app X =
      a.inv.app.app X ≫ (S.prepend U).map (b.inv.app.app X) ≫
        (S.preTensor U V).inv.app.app (N.run.obj X) := by
  simp only [pair,nest,Iso.trans_inv,whiskerRightIso_inv,whiskerLeftIso_inv,
    comp_at,right_at,left_at,inv_at]
  erw [comp_id,assoc]
  rfl

end CatLib.CrossedSystem.LinearData
