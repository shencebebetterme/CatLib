/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:38:54 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.Order.Fin.Basic

/-! # The monoidal nerve in positive degrees

An n-simplex assigns objects to its edges and product maps to its
triangles. The tetrahedra express associativity. The vertex tuples are weakly
increasing, so the units and their structure maps are retained.
For a monoidal groupoid every product map is invertible.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

section
variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    (F : A ⥤ B) [F.Monoidal] {M N P L R X : A}

/-- A strong monoidal functor transports the associativity square, even
when all four multiplication maps use arbitrary target identifications. -/
theorem map_associative_square
    (a : M ⊗ N ⟶ L) (b : L ⊗ P ⟶ X) (c : N ⊗ P ⟶ R) (d : M ⊗ R ⟶ X)
    (e : a ▷ P ≫ b = (α_ M N P).hom ≫ M ◁ c ≫ d) :
    (μ F M N ≫ F.map a) ▷ F.obj P ≫ μ F L P ≫ F.map b =
      (α_ (F.obj M) (F.obj N) (F.obj P)).hom ≫
        F.obj M ◁ (μ F N P ≫ F.map c) ≫ μ F M R ≫ F.map d := by
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc,
    μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp, e]
  rw [Functor.map_comp, associativity_assoc]

end

/-- A simplex in the nerve of the one-object bicategory of a monoidal category. -/
structure MonoidalSimplex (M : Type*) [Category* M] [MonoidalCategory M] (n : ℕ) where
  edge : ∀ {i j : Fin (n+1)}, i ≤ j → M
  triangle : ∀ {i j l : Fin (n+1)} (p : i ≤ j) (q : j ≤ l),
    edge p ⊗ edge q ⟶ edge (p.trans q)
  square : ∀ {i j l t : Fin (n+1)} (p : i ≤ j) (q : j ≤ l) (r : l ≤ t),
    triangle p q ▷ edge r ≫ triangle (p.trans q) r =
      (α_ (edge p) (edge q) (edge r)).hom ≫ edge p ◁ triangle q r ≫ triangle p (q.trans r)

namespace MonoidalSimplex
variable {M N : Type*} [Category* M] [Category* N] [MonoidalCategory M] [MonoidalCategory N]
    {m n : ℕ}

/-- Change the ordered list of vertices. Repetition is allowed. -/
def reindex (x : MonoidalSimplex M n) (f : Fin (m+1) →o Fin (n+1)) : MonoidalSimplex M m where
  edge p := x.edge (f.monotone p)
  triangle p q := x.triangle (f.monotone p) (f.monotone q)
  square p q r := x.square (f.monotone p) (f.monotone q) (f.monotone r)

/-- Restrict to a chosen list of vertices. -/
def restrict (x : MonoidalSimplex M n) (u : Fin (m+1) ↪o Fin (n+1)) : MonoidalSimplex M m :=
  x.reindex u.toOrderHom

/-- Omit one vertex. -/
def face (x : MonoidalSimplex M (n+1)) (i : Fin (n+2)) : MonoidalSimplex M n :=
  x.restrict i.succAboveOrderEmb

/-- The map of simplices induced by a monoidal functor. -/
def map (F : M ⥤ N) [F.Monoidal] (x : MonoidalSimplex M n) : MonoidalSimplex N n where
  edge p := F.obj (x.edge p)
  triangle p q := μ F _ _ ≫ F.map (x.triangle p q)
  square p q r := map_associative_square F _ _ _ _ (x.square p q r)

/-- Composition of simplex maps agrees with composition of actions. -/
theorem map_comp {R : Type*} [Category* R] [MonoidalCategory R]
    (F : M ⥤ N) [F.Monoidal] (G : N ⥤ R) [G.Monoidal] (x : MonoidalSimplex M n) :
    x.map (F ⋙ G) = (x.map F).map G := by
  simp only [map, Functor.comp_obj, Functor.comp_map, comp_μ, Category.assoc, Functor.map_comp]

theorem map_face (F : M ⥤ N) [F.Monoidal] (x : MonoidalSimplex M (n+1)) (i : Fin (n+2)) :
    (x.map F).face i = (x.face i).map F := rfl

theorem face_face (x : MonoidalSimplex M (n+2)) (i k : Fin (n+3)) (j l : Fin (n+2))
    (h : ∀ a : Fin (n+1), i.succAbove (j.succAbove a) = k.succAbove (l.succAbove a)) :
    (x.face i).face j = (x.face k).face l := by
  exact congrArg x.restrict (show j.succAboveOrderEmb.trans i.succAboveOrderEmb =
      l.succAboveOrderEmb.trans k.succAboveOrderEmb from DFunLike.ext _ _ h)

end MonoidalSimplex

end CatLib
