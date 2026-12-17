/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:34:45 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.OrthogonalProduct
public import CatLib.TensorCategory.Extension.GradedReassociation

/-!
# Reassociation on an orthogonal sum

A natural isomorphism on each triple of pieces is automatically natural
for arbitrary morphisms in the orthogonal sum. Only the behavior of the
products on nonzero objects is needed to obtain a faithful grading.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrthogonalSum.Products
open CategoryTheory
open scoped Prod
set_option backward.isDefEq.respectTransparency false

universe w u v
variable {k : Type*} [Field k] {I : Type w} {D : I → Type u} [∀ i, Category.{v} (D i)]
  [∀ i, Preadditive (D i)] [∀ i, Linear k (D i)] (T : Products k D (OrthogonalSum D))

/-- Comparisons of the two iterated products, natural within each triple
of components. No pentagon or choice of unit is imposed. -/
structure Comparisons where
  app (X Y Z : OrthogonalSum D) : T.obj (T.obj X Y) Z ≅ T.obj X (T.obj Y Z)
  natural {i j l : I} {x x' : D i} {y y' : D j} {z z' : D l}
      (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') :
    T.map ((T.functor i j).map (f ×ₘ g)) ((inclusion D l).map h) ≫
      (app ⟨i,x'⟩ ⟨j,y'⟩ ⟨l,z'⟩).hom =
    (app ⟨i,x⟩ ⟨j,y⟩ ⟨l,z⟩).hom ≫
      T.map ((inclusion D i).map f) ((T.functor j l).map (g ×ₘ h))

namespace Comparisons

variable {T} (a : T.Comparisons)

/-- Naturality across all tags follows because an off-diagonal arrow is zero. -/
theorem naturality {X X' Y Y' Z Z' : OrthogonalSum D}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    T.map (T.map f g) h ≫ (a.app X' Y' Z').hom =
      (a.app X Y Z).hom ≫ T.map f (T.map g h) := by
  induction f using hom_induction with
  | zero => simp
  | single i f =>
    induction g using hom_induction with
    | zero => simp
    | single j g =>
      induction h using hom_induction with
      | zero => simp
      | single l h =>
        rw [map_single, map_single]
        exact a.natural f g h

/-- The resulting bilinear multiplication and invertible reassociation
on the homogeneous category. -/
def reassociation : TensorReassociation (OrthogonalSum D) where
  tensor := T.obj
  map f g := T.map f g
  map_id := T.map_id
  map_comp := T.map_comp
  α X Y Z := (a.app X Y Z).hom
  naturality := a.naturality

/-- A nonzero product on every pair of nonzero inputs gives the grading
data used by homogeneous fusion reconstruction. -/
def grading [Group I]
    (deg : ∀ (i j : I) (x : D i) (y : D j), ((T.functor i j).obj (x,y)).degree = i*j)
    (nz : ∀ i, ∃ x : D i, 𝟙 x ≠ 0)
    (mul : ∀ (i j : I) (x : D i) (y : D j), 𝟙 x ≠ 0 → 𝟙 y ≠ 0 →
      𝟙 ((T.functor i j).obj (x,y)) ≠ 0) :
    a.reassociation.GradedStructure k I where
  grade := degree
  grade_tensor X Y := deg _ _ X.obj Y.obj
  orthogonal := orthogonal
  nonempty i := by
    obtain ⟨x,hx⟩ := nz i
    exact ⟨⟨i,x⟩,rfl,fun e => hx (congrFun e ⟨rfl⟩)⟩
  tensor_nonzero {X Y} hx hy := by
    apply mul X.degree Y.degree X.obj Y.obj
    · intro e
      apply hx
      funext h
      exact e
    · intro e
      apply hy
      funext h
      exact e
  iso X Y Z := (a.app X Y Z).isIso_hom
  map_add f f' g := by
    change T.map (f + f') g = _
    rw [map_add]
    rfl
  map_add' f g g' := (T.map f).map_add g g'
  map_smul r f g := by
    change T.map (r • f) g = _
    rw [map_smul]
    rfl
  map_smul' r f g := (T.map f).map_smul r g

end Comparisons
end CatLib.OrthogonalSum.Products
