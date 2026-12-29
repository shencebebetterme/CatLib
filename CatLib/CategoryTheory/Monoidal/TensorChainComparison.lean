/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:59:20 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorChain

@[expose] public section

/-! # Testing the pentagon on a homogeneous chart

The categories on the ten edges of a four-simplex need not be equal.
Embedding each of them into one category with tensor products compares
the two pentagons, using only faithfulness on the long edge.
-/

noncomputable section
namespace CatLib.TensorChain
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4800
variable {ι : Type*} [Preorder ι]

/-- Pairwise comparisons of the products intertwining the reassociators. -/
structure Comparison (x : TensorChain ι) (D : TensorChain ι) where
  F {i j : ι} (p : i ≤ j) : x.Obj p ⥤ D.Obj p
  μ {i j l : ι} {p : i ≤ j} {q : j ≤ l} (X : x.Obj p) (Y : x.Obj q) :
    D.tensor ((F p).obj X) ((F q).obj Y) ≅ (F (p.trans q)).obj (x.tensor X Y)
  natural {i j l : ι} {p : i ≤ j} {q : j ≤ l}
      {X X' : x.Obj p} {Y Y' : x.Obj q} (f : X ⟶ X') (g : Y ⟶ Y') :
    D.map ((F p).map f) ((F q).map g) ≫ (μ X' Y').hom =
      (μ X Y).hom ≫ (F (p.trans q)).map (x.map f g)
  assoc {i j l m : ι} {p : i ≤ j} {q : j ≤ l} {r : l ≤ m}
      (X : x.Obj p) (Y : x.Obj q) (Z : x.Obj r) :
    D.right (μ X Y).hom ((F r).obj Z) ≫ (μ (x.tensor X Y) Z).hom ≫
      (F (p.trans (q.trans r))).map (x.α X Y Z) =
    D.α ((F p).obj X) ((F q).obj Y) ((F r).obj Z) ≫
      D.left ((F p).obj X) (μ Y Z).hom ≫ (μ X (x.tensor Y Z)).hom

namespace Comparison
variable {x : TensorChain ι} {D : TensorChain ι} (j : x.Comparison D)
    {a b c d e : ι} {p : a ≤ b} {q : b ≤ c} {r : c ≤ d} {s : d ≤ e}
attribute [reassoc] assoc

@[reassoc] theorem natural_left (X : x.Obj p) {Y Z : x.Obj q} (g : Y ⟶ Z) :
    D.left ((j.F p).obj X) ((j.F q).map g) ≫ (j.μ X Z).hom =
      (j.μ X Y).hom ≫ (j.F (p.trans q)).map (x.left X g) := by
  have h := j.natural (𝟙 X) g
  erw [CategoryTheory.Functor.map_id] at h
  exact h

@[reassoc] theorem natural_right {X Y : x.Obj p} (f : X ⟶ Y) (Z : x.Obj q) :
    D.right ((j.F p).map f) ((j.F q).obj Z) ≫ (j.μ Y Z).hom =
      (j.μ X Z).hom ≫ (j.F (p.trans q)).map (x.right f Z) := by
  have h := j.natural f (𝟙 Z)
  erw [CategoryTheory.Functor.map_id] at h
  exact h

local notation "F₀" => j.F (p.trans (q.trans (r.trans s)))

/-- The same comparison works for a pentagon with a central factor at the
target. In a linear category this includes every scalar pentagon. -/
theorem pentagon_iff_central [(F₀).Faithful] (W : x.Obj p) (X : x.Obj q) (Y : x.Obj r) (Z : x.Obj s)
    (u : ∀ X : x.Obj (p.trans (q.trans (r.trans s))), X ⟶ X)
    (v : ∀ X : D.Obj (p.trans (q.trans (r.trans s))), X ⟶ X)
    (h : ∀ X, (F₀).map (u X) = v ((F₀).obj X))
    (comm : ∀ {X Y} (f : X ⟶ Y), v X ≫ f = f ≫ v Y) :
    x.right (x.α W X Y) Z ≫ x.α W (x.tensor X Y) Z ≫ x.left W (x.α X Y Z) =
      x.α (x.tensor W X) Y Z ≫ x.α W X (x.tensor Y Z) ≫ u _ ↔
    D.right (D.α ((j.F p).obj W) ((j.F q).obj X) ((j.F r).obj Y)) ((j.F s).obj Z) ≫
        D.α ((j.F p).obj W) (D.tensor ((j.F q).obj X) ((j.F r).obj Y)) ((j.F s).obj Z) ≫
        D.left ((j.F p).obj W) (D.α ((j.F q).obj X) ((j.F r).obj Y) ((j.F s).obj Z)) =
      D.α (D.tensor ((j.F p).obj W) ((j.F q).obj X)) ((j.F r).obj Y) ((j.F s).obj Z) ≫
        D.α ((j.F p).obj W) ((j.F q).obj X) (D.tensor ((j.F r).obj Y) ((j.F s).obj Z)) ≫ v _ := by
  have h₁ : IsIso (D.right (j.μ (x.tensor W X) Y).hom ((j.F s).obj Z)) :=
    (D.tensorRight _ _).map_isIso _
  have h₀ : IsIso (D.right (j.μ W X).hom ((j.F r).obj Y)) :=
    (D.tensorRight _ _).map_isIso _
  have h₂ : IsIso (D.right (D.right (j.μ W X).hom ((j.F r).obj Y)) ((j.F s).obj Z)) :=
    (D.tensorRight _ _).map_isIso _
  have h₃ : IsIso (D.left ((j.F p).obj W) (j.μ X (x.tensor Y Z)).hom) :=
    (D.tensorLeft _ _).map_isIso _
  have h₅ : IsIso (D.left ((j.F q).obj X) (j.μ Y Z).hom) :=
    (D.tensorLeft _ _).map_isIso _
  have h₄ : IsIso (D.left ((j.F p).obj W) (D.left ((j.F q).obj X) (j.μ Y Z).hom)) :=
    (D.tensorLeft _ _).map_isIso _
  rw [← (F₀).map_injective.eq_iff, ← cancel_epi (j.μ (x.tensor (x.tensor W X) Y) Z).hom,
    ← cancel_epi (D.right (j.μ (x.tensor W X) Y).hom ((j.F s).obj Z)),
    ← cancel_epi (D.right (D.right (j.μ W X).hom ((j.F r).obj Y)) ((j.F s).obj Z))]
  have r₁ := congrArg (fun f => D.right f ((j.F s).obj Z)) (j.assoc W X Y)
  have l₁ := congrArg (D.left ((j.F p).obj W)) (j.assoc X Y Z)
  simp only [D.right_comp, D.left_comp] at r₁ l₁
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, h,
    ← j.natural_right_assoc,
    reassoc_of% r₁, j.assoc_assoc, D.naturality_middle_assoc, ← j.natural_left, reassoc_of% l₁,
    j.assoc_assoc, D.naturality_first_assoc, ← D.exchange_assoc, j.assoc_assoc,
    D.naturality_last_assoc]
  simp only [← comm, ← Category.assoc, cancel_mono]

theorem pentagon_iff [(F₀).Faithful] (W : x.Obj p) (X : x.Obj q) (Y : x.Obj r) (Z : x.Obj s) :
    x.right (x.α W X Y) Z ≫ x.α W (x.tensor X Y) Z ≫ x.left W (x.α X Y Z) =
      x.α (x.tensor W X) Y Z ≫ x.α W X (x.tensor Y Z) ↔
    D.right (D.α ((j.F p).obj W) ((j.F q).obj X) ((j.F r).obj Y)) ((j.F s).obj Z) ≫
        D.α ((j.F p).obj W) (D.tensor ((j.F q).obj X) ((j.F r).obj Y)) ((j.F s).obj Z) ≫
        D.left ((j.F p).obj W) (D.α ((j.F q).obj X) ((j.F r).obj Y) ((j.F s).obj Z)) =
      D.α (D.tensor ((j.F p).obj W) ((j.F q).obj X)) ((j.F r).obj Y) ((j.F s).obj Z) ≫
        D.α ((j.F p).obj W) ((j.F q).obj X) (D.tensor ((j.F r).obj Y) ((j.F s).obj Z)) := by
  simpa only [Category.comp_id] using
    j.pentagon_iff_central W X Y Z (fun X => 𝟙 X) (fun X => 𝟙 X)
      (fun X => (F₀).map_id X) (by intros; simp only [Category.id_comp, Category.comp_id])

end Comparison
end CatLib.TensorChain
