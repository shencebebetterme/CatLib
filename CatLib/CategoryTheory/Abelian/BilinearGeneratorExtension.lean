/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:30:12 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneHomTensor
public import CatLib.CategoryTheory.Abelian.FiniteWattsEvaluation

/-! # Natural transformations on pairs of generators

A map intertwining the endomorphisms at a pair of projective generators
extends uniquely to a transformation between right exact bifunctors.
We extend in the two variables successively, using the tensor presentations.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightExactBilinearFunctor
open CategoryTheory Limits TensorPresentation
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

universe v
variable {k : Type*} [Field k] {C D A : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} A]
    [Abelian C] [Abelian D] [Abelian A] [Linear k C] [Linear k D] [Linear k A]
    {P : C} {Q : D} (p : GeneratesByFiniteSums P) (q : GeneratesByFiniteSums Q)
    {F G : RightExactBilinearFunctor k C D A}

include p q in
/-- Images of pairs of maps from the generators jointly detect maps out of a value. -/
theorem hom_ext_on_pairs (F : RightExactBilinearFunctor k C D A)
    {X : C} {Y : D} {Z : A} {a b : F.obj.obj (X,Y) ⟶ Z}
    (h : ∀ (x : P ⟶ X) (y : Q ⟶ Y), F.obj.map (x ×ₘ y) ≫ a = F.obj.map (x ×ₘ y) ≫ b) :
    a = b := by
  let L := Prod.sectL C Q ⋙ F.obj
  let R := Prod.sectR X D ⋙ F.obj
  let : L.Additive := F.additiveLeft Q
  let : R.Additive := F.additiveRight X
  let : PreservesFiniteColimits L := (F.property.1 Q).1
  let : PreservesFiniteColimits R := (F.property.2 X).1
  apply hom_ext_of_generates Q R q
  intro y
  apply hom_ext_of_generates P L p
  intro x
  simpa [L,R, ← Category.assoc, ← Functor.map_comp] using h x y

include p q in
/-- Evaluation at the generating pair is faithful. -/
theorem natTrans_ext_on_pair {α β : F.obj ⟶ G.obj} (h : α.app (P,Q) = β.app (P,Q)) :
    α = β := by
  apply NatTrans.ext
  funext X
  apply hom_ext_on_pairs p q F
  intro x y
  rw [α.naturality, β.naturality, h]

variable [Projective P] [Projective Q]

include p q in
/-- Extend a single intertwiner at the generating pair. -/
theorem existsUnique_natTrans_on_pair (a : F.obj.obj (P,Q) ⟶ G.obj.obj (P,Q))
    (ha : ∀ (x : P ⟶ P) (y : Q ⟶ Q),
      F.obj.map (x ×ₘ y) ≫ a = a ≫ G.obj.map (x ×ₘ y)) :
    ∃! α : F.obj ⟶ G.obj, α.app (P,Q) = a := by
  let L := Prod.sectL C Q ⋙ F.obj
  let M := Prod.sectL C Q ⋙ G.obj
  let : L.Additive := F.additiveLeft Q
  let : M.Additive := G.additiveLeft Q
  let : PreservesFiniteColimits L := (F.property.1 Q).1
  obtain ⟨α,hα,_⟩ := existsUnique_natTrans P (F := L) (G := M) p a (fun x => ha x (𝟙 Q))
  have left {X : C} (x : P ⟶ X) :
      F.obj.map (x ×ₘ 𝟙 Q) ≫ α.app X = a ≫ G.obj.map (x ×ₘ 𝟙 Q) := by
    rw [← hα]
    exact α.naturality x
  have comm (X : C) (y : Q ⟶ Q) :
      F.obj.map (𝟙 X ×ₘ y) ≫ α.app X = α.app X ≫ G.obj.map (𝟙 X ×ₘ y) := by
    apply hom_ext_of_generates P L p
    intro x
    change F.obj.map (x ×ₘ 𝟙 Q) ≫ _ = F.obj.map (x ×ₘ 𝟙 Q) ≫ _
    have sq : F.obj.map (x ×ₘ 𝟙 Q) ≫ F.obj.map (𝟙 X ×ₘ y) =
        F.obj.map (𝟙 P ×ₘ y) ≫ F.obj.map (x ×ₘ 𝟙 Q) := by simp [← Functor.map_comp]
    rw [← Category.assoc, sq, Category.assoc, left, ← Category.assoc, ha,
      ← Category.assoc (F.obj.map (x ×ₘ 𝟙 Q)), left, Category.assoc, Category.assoc]
    simp [← Functor.map_comp]
  have right (X : C) : ∃ β : Prod.sectR X D ⋙ F.obj ⟶ Prod.sectR X D ⋙ G.obj,
      β.app Q = α.app X := by
    let R := Prod.sectR X D ⋙ F.obj
    let S := Prod.sectR X D ⋙ G.obj
    let : R.Additive := F.additiveRight X
    let : S.Additive := G.additiveRight X
    let : PreservesFiniteColimits R := (F.property.2 X).1
    exact (existsUnique_natTrans Q (F := R) (G := S) q (α.app X) (comm X)).exists
  choose β hβ using right
  have pair {X : C} {Y : D} (x : P ⟶ X) (y : Q ⟶ Y) :
      F.obj.map (x ×ₘ y) ≫ (β X).app Y = a ≫ G.obj.map (x ×ₘ y) := by
    have hz : F.obj.map (𝟙 X ×ₘ y) ≫ (β X).app Y =
        α.app X ≫ G.obj.map (𝟙 X ×ₘ y) := by
      rw [← hβ X]
      exact (β X).naturality y
    have eq : x ×ₘ y = (x ×ₘ 𝟙 Q) ≫ (𝟙 X ×ₘ y) := by simp
    rw [eq, Functor.map_comp, Category.assoc, hz, ← Category.assoc, left,
      Category.assoc, Functor.map_comp]
  have nat {X Y : C × D} (f : X ⟶ Y) :
      F.obj.map f ≫ (β Y.1).app Y.2 = (β X.1).app X.2 ≫ G.obj.map f := by
    apply hom_ext_on_pairs p q F
    intro x y
    rw [← Category.assoc, ← Functor.map_comp, ← Category.assoc, pair, Category.assoc,
      ← Functor.map_comp]
    exact pair (x ≫ f.1) (y ≫ f.2)
  refine ⟨⟨fun X => (β X.1).app X.2,@nat⟩,(hβ P).trans hα,?_⟩
  intro γ hγ
  exact natTrans_ext_on_pair p q (F := F) (G := G) (hγ.trans ((hβ P).trans hα).symm)

end CatLib.RightExactBilinearFunctor
