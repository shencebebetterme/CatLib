/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:19:18 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossedSystemActionEdges

/-! # The canonical generator image on homogeneous pairs -/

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


theorem action_double (g h : G) (V : D) :
    (pair S.neutralAction (across (S.crossOp g ((S.data.twist h).obj V)) (S.crossOp h V))
      (S.productOp g h)).hom =
      S.neutralAction.map (S.data.chi g h V).hom ▷ S.lineOp (g*h) ≫
        (pair S.neutralAction (FactorTrees.append (S.productOp g h) _) (S.crossOp (g*h) V)).hom := by
  rw [← Iso.comp_inv_eq,← Iso.eq_inv_comp]
  apply RightTranslation.ext
  intro X
  let x := S.basic X
  let l := S.degree X
  let q := mul_assoc g h l
  let y := x.act q
  let A := (S.data.twist g).obj ((S.data.twist h).obj V)
  let U := S.data.factor g h
  have a := (x.pre V).product_edge g (h := h) rfl q rfl
  have b := (x.cross_edge q V).pre U
  have c := y.inv_tensor_edge U ((S.data.twist (g*h)).obj V)
  have d := (x.cross_edge (g := h) rfl V).act (g := g) rfl
  have e := (x.act (g := h) rfl).cross_edge (g := g) rfl ((S.data.twist h).obj V)
  have f := (x.product_edge g (h := h) rfl q rfl).pre A
  have t := y.inv_tensor_edge A U
  have u := y.map_edge (S.data.chi g h V).hom
  simp only [comp_at,right_at,pair_at,FactorTrees.append,across,FactorTrees.insert,
    Iso.trans_inv,Iso.symm_inv,whiskerLeftIso_inv,whiskerRightIso_inv,left_at,
    assoc_at,inv_at]
  erw [comp_id,id_comp,comp_id,comp_id]
  conv_rhs => lhs; rw [assoc]
  apply (a.comp (b.comp c)).equal ((d.comp (e.comp (f.comp t))).comp u)
  have w := S.coherent.compose_linear l (rfl : g*h = g*h) rfl V (show S.Pairs from X).obj
  unfold FactorSquare at w
  rw [← assoc]
  erw [w]
  simp only [FactorSquare.pass,FactorTrees.insert,FactorTranslation.lift,Iso.trans_hom,
    Iso.symm_hom,Iso.refl_hom,whiskerRightIso_hom,whiskerLeftIso_hom,whiskerLeft_id,
    Functor.mapIso_hom,comp_id,assoc]
  erw [Iso.hom_inv_id,comp_id]
  rfl

theorem action_triple (g h l : G) :
    (liftPair S.neutralAction (S.productOp h l) (S.productOp g (h*l))
        (S.crossOp g (S.data.factor h l))).hom ≫ (α_ (S.lineOp g) (S.lineOp h) (S.lineOp l)).inv =
      S.neutralAction.map (S.data.omega g h l).hom ▷ S.lineOp (g*(h*l)) ≫
        (pair S.neutralAction (FactorTrees.append (S.productOp g h) _)
          (whiskerLeftIso _ (eqToIso (congrArg S.lineOp (mul_assoc g h l).symm)) ≪≫
            S.productOp (g*h) l)).hom := by
  rw [← Iso.eq_inv_comp,← assoc,← Iso.comp_inv_eq]
  apply RightTranslation.ext
  intro X
  let x := S.basic X
  let b := S.degree X
  have d := mul_assoc g h l
  have v := mul_assoc h l b
  have r : (g*(h*l))*b = g*(h*(l*b)) := by simp only [mul_assoc]
  have s := mul_assoc g h (l*b)
  let y := x.act r
  let A := (S.data.twist g).obj (S.data.factor h l)
  let U := S.data.factor g h
  have a := (x.act (g := l) rfl).product_edge g (h := h) rfl s rfl
  have c := (x.product_at_edge d rfl r s).pre U
  have u := y.inv_tensor_edge U (S.data.factor (g*h) l)
  have e := (x.product_edge h (h := l) rfl v rfl).act (g := g) rfl
  have f := (x.act v).cross_edge (g := g) rfl (S.data.factor h l)
  have t := (x.product_edge g v r rfl).pre A
  have i := y.inv_tensor_edge A (S.data.factor g (h*l))
  have j := y.map_edge (S.data.omega g h l).hom
  simp only [liftPair,comp_at,right_at,pair_at,FactorTrees.append,FactorTrees.insert,
    Iso.trans_inv,Iso.symm_inv,whiskerLeftIso_inv,whiskerRightIso_inv,left_at,assoc_at,inv_at]
  erw [id_comp,comp_id,comp_id,comp_id]
  conv_rhs => lhs; rw [assoc]
  simp only [Iso.trans_inv,whiskerLeftIso_inv,comp_at,left_at] at c
  exact (a.comp (c.comp u)).equal ((e.comp (f.comp (t.comp i))).comp j)
    (S.coherent.translation_pentagon b (rfl : g*h = g*h) rfl rfl d rfl v rfl _).symm

/-- The regular image of the crossed system acts on its own category of pairs. -/
def regularImage : S.data.Image S.neutralAction where
  line := S.lineOp
  inv := S.line_invertible
  cross := S.crossOp
  product := S.productOp
  natural g {_V _W} f := S.action_natural g f
  tensor := S.action_tensor
  double := S.action_double
  triple := S.action_triple

end CatLib.CrossedSystem.LinearData
