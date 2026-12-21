/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:00:01 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Crossed.Obstruction.Propagation
public import CatLib.CategoryTheory.Monoidal.CrossedSystemCharts
public import CatLib.CategoryTheory.Linear.ScaleIso

/-! # The pentagon on homogeneous pairs with an arbitrary scalar defect -/
@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem
open CategoryTheory MonoidalCategory Category FactorTrees FactorTransport
open FactorSquare FactorTranslation
set_option maxHeartbeats 1200000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
namespace PreData
open OrthogonalSum
variable {k G D : Type*} [Field k] [Group G] [Category* D] [MonoidalCategory D]
    [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
    (S : PreData k G D) {c : G → G → G → G → kˣ}

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
theorem Chart.Tracks.smul {S : PreData k G D} {X Y : S.Pairs} {g : G} {A B : D}
    {x : S.Chart X g A} {y : S.Chart Y g B} {f : X ⟶ Y} {u : A ⟶ B}
    (w : x.Tracks y f u) (s : k) : x.Tracks y (s • f) (s • u) := by
  unfold Chart.Tracks at *
  rw [Linear.smul_comp,Functor.map_smul,Linear.comp_smul,w]

theorem inverse_weight (t : S.data.Defect c) (X Y Z V : S.Pairs) :
    (c X.degree Y.degree Z.degree V.degree : k) •
      (S.reassoc.left X (S.app Y Z V).hom ≫
        (S.app X (S.products.obj Y Z) V).hom ≫ S.reassoc.right (S.app X Y Z).hom V) =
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
  apply ((a₁.comp (a₂.comp a₃)).smul _).equal (b₁.comp b₂)
  have eq := t.pairs S.compatible b (rfl : g*h = g*h) (rfl : h*l = h*l)
    (rfl : l*b = l*b) d rfl w rfl X.obj Y.obj Z.obj V.obj
  simp only [mulMap,CategoryTheory.Functor.map_id,id_tensorHom,tensorHom_id]
  exact eq


theorem weight (t : S.data.Defect c) (X Y Z V : S.Pairs) :
    S.reassoc.right (S.reassoc.α X Y Z) V ≫ S.reassoc.α X (S.reassoc.tensor Y Z) V ≫
      S.reassoc.left X (S.reassoc.α Y Z V) =
    c X.degree Y.degree Z.degree V.degree •
      (S.reassoc.α (S.reassoc.tensor X Y) Z V ≫ S.reassoc.α X Y (S.reassoc.tensor Z V)) := by
  let a := (S.reassoc.tensorLeft X).mapIso (S.app Y Z V)
  let b := S.app X (S.products.obj Y Z) V
  let f := (S.reassoc.tensorRight V).mapIso (S.app X Y Z)
  let d := S.app X Y (S.products.obj Z V)
  let e := S.app (S.products.obj X Y) Z V
  let s := c X.degree Y.degree Z.degree V.degree
  have eq : scaleIsoByUnit s (a ≪≫ b ≪≫ f) = d ≪≫ e := Iso.ext (S.inverse_weight t X Y Z V)
  have h : (a ≪≫ b ≪≫ f).inv = s • (d ≪≫ e).inv := by
    rw [← eq]
    change _ = s • (s⁻¹ • (a ≪≫ b ≪≫ f).inv)
    rw [smul_inv_smul]
  rw [Iso.trans_inv,Iso.trans_inv,Iso.trans_inv,assoc] at h
  exact h

end PreData
end CatLib.CrossedSystem
