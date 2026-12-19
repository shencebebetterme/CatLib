/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:09:33 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossedSystemLineators

/-! # The action of neutral objects and lines by right module endofunctors -/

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

theorem pre_pentagon (V : D) (X Y Z : S.Pairs) :
    (S.prepend V).map (S.app X Y Z).hom ≫ (S.preIso V (S.products.obj X Y) Z).hom ≫
        S.products.map (S.preIso V X Y).hom (𝟙 Z) =
      (S.preIso V X (S.products.obj Y Z)).hom ≫ (S.app ((S.prepend V).obj X) Y Z).hom := by
  let x := S.basic X
  let y := S.basic Y
  let z := S.basic Z
  have q := mul_assoc X.degree Y.degree Z.degree
  have a := (x.edge y z rfl rfl q rfl).pre V
  have b := (x.mul y rfl).pre_edge z q V
  have c := (x.pre_edge y rfl V).tensor z.identity q
  have d := x.pre_edge (y.mul z rfl) rfl V
  have e := (x.pre V).edge y z rfl rfl q rfl
  apply (a.comp (b.comp c)).equal (d.comp e)
  simp only [mulMap,CategoryTheory.Functor.map_id,tensorHom_id,reassociate,
    Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom]
  unfold CrossedSystem.mul
  monoidal

theorem act_pentagon (g : G) (X Y Z : S.Pairs) :
    (S.shift g).map (S.app X Y Z).hom ≫ (S.actIso g (S.products.obj X Y) Z).hom ≫
        S.products.map (S.actIso g X Y).hom (𝟙 Z) =
      (S.actIso g X (S.products.obj Y Z)).hom ≫ (S.app ((S.shift g).obj X) Y Z).hom := by
  let x := S.basic X
  let y := S.basic Y
  let z := S.basic Z
  let h := X.degree
  let l := Y.degree
  let b := Z.degree
  have d := mul_assoc g h l
  have v := mul_assoc h l b
  have r : (g*(h*l))*b = g*(h*(l*b)) := by simp only [mul_assoc]
  have s := mul_assoc g h (l*b)
  have a₁ := (x.edge y z rfl rfl v rfl).act (g := g) rfl
  have a₂ := (x.mul y rfl).act_edge z rfl v r rfl
  have a₃ := (x.act_edge y rfl rfl d rfl).tensor z.identity r
  have b₁ := x.act_edge (y.mul z rfl) rfl rfl s rfl
  have b₂ := (x.act (g := g) rfl).edge y z d rfl r s
  apply (a₁.comp (a₂.comp a₃)).equal (b₁.comp b₂)
  simp only [mulMap,CategoryTheory.Functor.map_id,tensorHom_id]
  exact S.coherent.pair_pentagon b (rfl : g*h = g*h) rfl rfl d rfl v rfl X.obj Y.obj Z.obj

def neutralOp (V : D) : RightTranslation S.Part where
  run := S.prepend V
  σ := S.preIso V
  natural := S.pre_nat V
  pentagon X Y Z := by
    rw [S.inv_app,S.inv_app]
    exact S.pre_pentagon V X Y Z

def lineOp (g : G) : RightTranslation S.Part where
  run := S.shift g
  σ := S.actIso g
  natural := S.act_nat g
  pentagon X Y Z := by
    rw [S.inv_app,S.inv_app]
    exact S.act_pentagon g X Y Z

end CatLib.CrossedSystem.LinearData
