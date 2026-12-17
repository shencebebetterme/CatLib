/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:31:53 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.OrthogonalSum
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Extending products across different degrees

A collection of bilinear bifunctors on pairs of components extends to
the orthogonal sums by zero on off-diagonal arrows. The product on objects
and the restriction to each pair of components are unchanged.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped Classical Prod
set_option backward.isDefEq.respectTransparency false

section Bilinear
variable (k : Type*) [Field k] {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E] [Linear k C] [Linear k D] [Linear k E]

/-- Linearity on pairs of morphisms, obtained by factoring `(f,g)` as
`(f,𝟙) ≫ (𝟙,g)` and using linearity on the two slices. -/
def bilinearHom (F : C × D ⥤ E) (X X' : C) (Y Y' : D)
    [(Prod.sectL C Y ⋙ F).Additive] [(Prod.sectL C Y ⋙ F).Linear k]
    [(Prod.sectR X' D ⋙ F).Additive] [(Prod.sectR X' D ⋙ F).Linear k] :
    (X ⟶ X') →ₗ[k] (Y ⟶ Y') →ₗ[k] (F.obj (X,Y) ⟶ F.obj (X',Y')) :=
  (Linear.comp (S := k) _ (F.obj (X',Y)) _).compl₁₂
    ((Prod.sectL C Y ⋙ F).mapLinearMap k) ((Prod.sectR X' D ⋙ F).mapLinearMap k)

theorem bilinearHom_apply (F : C × D ⥤ E) {X X' : C} {Y Y' : D}
    [(Prod.sectL C Y ⋙ F).Additive] [(Prod.sectL C Y ⋙ F).Linear k]
    [(Prod.sectR X' D ⋙ F).Additive] [(Prod.sectR X' D ⋙ F).Linear k]
    (f : X ⟶ X') (g : Y ⟶ Y') :
    bilinearHom k F X X' Y Y' f g = F.map (f ×ₘ g) := by
  change F.map (f ×ₘ 𝟙 Y) ≫ F.map (𝟙 X' ×ₘ g) = _
  rw [← F.map_comp]
  simp

end Bilinear

namespace OrthogonalSum
universe w u v
variable {I : Type w} {D : I → Type u} [∀ i, Category.{v} (D i)] [∀ i, Preadditive (D i)]

/-- An arrow is either zero or the image of an arrow in a single component. -/
@[elab_as_elim] theorem hom_induction
    {P : ∀ {X Y : OrthogonalSum D}, (X ⟶ Y) → Prop}
    {X Y : OrthogonalSum D} (f : X ⟶ Y)
    (zero : ∀ X Y, P (0 : X ⟶ Y))
    (single : ∀ i {x y : D i} (g : x ⟶ y), P ((inclusion D i).map g)) : P f := by
  obtain ⟨i,x⟩ := X
  obtain ⟨j,y⟩ := Y
  by_cases h : i = j
  · subst j
    exact single i (f ⟨rfl⟩)
  · rw [orthogonal f h]
    exact zero _ _

variable (k : Type*) [Field k] [∀ i, Linear k (D i)]

/-- Recover the original arrow when the tags coincide. -/
def component {i : I} (x y : D i) :
    ((inclusion D i).obj x ⟶ (inclusion D i).obj y) →ₗ[k] (x ⟶ y) where
  toFun f := f ⟨rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {E : Type*} [Category* E] [Preadditive E] [Linear k E]

/-- Componentwise multiplication taking values in a fixed linear category. -/
structure Products (D : I → Type u) [∀ i, Category.{v} (D i)] [∀ i, Preadditive (D i)]
    [∀ i, Linear k (D i)] (E : Type*) [Category* E] [Preadditive E] [Linear k E] where
  functor (i j : I) : D i × D j ⥤ E
  [addLeft (i j : I) (y : D j) : (Prod.sectL (D i) y ⋙ functor i j).Additive]
  [addRight (i j : I) (x : D i) : (Prod.sectR x (D j) ⋙ functor i j).Additive]
  [linLeft (i j : I) (y : D j) : (Prod.sectL (D i) y ⋙ functor i j).Linear k]
  [linRight (i j : I) (x : D i) : (Prod.sectR x (D j) ⋙ functor i j).Linear k]

attribute [instance] Products.addLeft Products.addRight Products.linLeft Products.linRight
namespace Products
variable {k} (T : Products k D E)

/-- Multiply any two tagged objects. -/
def obj (X Y : OrthogonalSum D) : E := (T.functor X.degree Y.degree).obj (X.obj,Y.obj)

/-- The unique bilinear extension by zero on off-diagonal maps. -/
def map : ∀ {X X' Y Y' : OrthogonalSum D},
    (X ⟶ X') →ₗ[k] (Y ⟶ Y') →ₗ[k] (T.obj X Y ⟶ T.obj X' Y')
  | ⟨i,x⟩, ⟨i',x'⟩, ⟨j,y⟩, ⟨j',y'⟩ => by
    by_cases hi : i = i'
    · subst i'
      by_cases hj : j = j'
      · subst j'
        exact (bilinearHom k (T.functor i j) x x' y y').compl₁₂ (component k x x') (component k y y')
      · exact 0
    · exact 0

theorem map_single {i j : I} {x x' : D i} {y y' : D j} (f : x ⟶ x') (g : y ⟶ y') :
    T.map ((inclusion D i).map f) ((inclusion D j).map g) = (T.functor i j).map (f ×ₘ g) := by
  simp only [map, inclusion]
  exact bilinearHom_apply k (T.functor i j) f g

@[simp] theorem map_id (X Y : OrthogonalSum D) : T.map (𝟙 X) (𝟙 Y) = 𝟙 (T.obj X Y) := by
  obtain ⟨i,x⟩ := X
  obtain ⟨j,y⟩ := Y
  exact (T.map_single (i := i) (j := j) (𝟙 x) (𝟙 y)).trans ((T.functor i j).map_id _)

theorem map_comp {X X' X'' Y Y' Y'' : OrthogonalSum D}
    (f : X ⟶ X') (g : Y ⟶ Y') (p : X' ⟶ X'') (q : Y' ⟶ Y'') :
    T.map f g ≫ T.map p q = T.map (f ≫ p) (g ≫ q) := by
  obtain ⟨i,x⟩ := X
  obtain ⟨i',x'⟩ := X'
  obtain ⟨i'',x''⟩ := X''
  obtain ⟨j,y⟩ := Y
  obtain ⟨j',y'⟩ := Y'
  obtain ⟨j'',y''⟩ := Y''
  by_cases e : i = i'
  case neg => rw [orthogonal f e]; simp
  subst i'
  by_cases e : i = i''
  case neg => rw [orthogonal p e]; simp
  subst i''
  by_cases e : j = j'
  case neg => rw [orthogonal g e]; simp
  subst j'
  by_cases e : j = j''
  case neg => rw [orthogonal q e]; simp
  subst j''
  obtain ⟨f,rfl⟩ := (inclusion D i).map_surjective (X := x) (Y := x') f
  obtain ⟨g,rfl⟩ := (inclusion D j).map_surjective (X := y) (Y := y') g
  obtain ⟨p,rfl⟩ := (inclusion D i).map_surjective (X := x') (Y := x'') p
  obtain ⟨q,rfl⟩ := (inclusion D j).map_surjective (X := y') (Y := y'') q
  rw [← Functor.map_comp, ← Functor.map_comp]
  erw [T.map_single f g, T.map_single p q, T.map_single (f ≫ p) (g ≫ q), ← Functor.map_comp]
  rfl

/-- The extended functor is defined on the entire category of pairs. -/
def total : OrthogonalSum D × OrthogonalSum D ⥤ E where
  obj X := T.obj X.1 X.2
  map f := T.map f.1 f.2
  map_id _ := T.map_id _ _
  map_comp f g := (T.map_comp f.1 f.2 g.1 g.2).symm

/-- Extension recovers the original functor on each pair of components. -/
def restriction (i j : I) :
    T.functor i j ≅ ((inclusion D i).prod (inclusion D j)) ⋙ T.total :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact (T.map_single f.1 f.2).symm

end Products
end OrthogonalSum
end CatLib
