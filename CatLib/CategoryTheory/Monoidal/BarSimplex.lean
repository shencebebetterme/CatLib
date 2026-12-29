/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:42:36 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Nerve
public import Mathlib.CategoryTheory.Monoidal.Discrete
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.Tuple.Reflection

/-! # Bar simplices of a monoidal action

The vertices in homogeneous coordinates are the successive partial
products of group elements. Dividing one vertex by the previous one
recovers the corresponding inhomogeneous input.
-/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalSimplex

open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {M : Type*} [Category* M] [MonoidalCategory M] {G : Type*} [Group G] {n : ℕ}

/-- Object labels in a discrete target determine a simplex. -/
theorem ext_discrete {x y : MonoidalSimplex (Discrete G) n}
    (h : ∀ {i j : Fin (n+1)} (p : i ≤ j), x.edge p = y.edge p) : x = y := by
  cases x with
  | mk e t h₁ =>
    cases y with
    | mk e' t' h₂ =>
      obtain rfl : @e = @e' := by funext i j p; exact h p
      obtain rfl : @t = @t' := by funext i j l p q; exact Subsingleton.elim _ _
      rfl

/-- The group simplex with successive vertices given by a tuple. -/
def vertices (x : Fin (n+1) → G) : MonoidalSimplex (Discrete G) n where
  edge {i j} _ := Discrete.mk ((x i)⁻¹ * x j)
  triangle {i j l} _ _ := Discrete.eqToHom' (by simp [mul_assoc])
  square _ _ _ := Subsingleton.elim _ _

/-- Omitting a vertex and then translating all remaining vertices by
one group element gives the same face. -/
theorem face_vertices (x : Fin (n+2) → G) (i : Fin (n+2)) (g : G) (y : Fin (n+1) → G)
    (h : ∀ a, x (i.succAbove a) = g * y a) :
    (vertices x).face i = vertices y := by
  apply ext_discrete
  intro a b p
  change Discrete.mk ((x (i.succAbove a))⁻¹ * x (i.succAbove b)) = Discrete.mk ((y a)⁻¹ * y b)
  rw [h,h]
  simp [mul_assoc]

variable {H : Type*} [Group H]

theorem map_vertices (f : G →* H) (x : Fin (n+1) → G) :
    (vertices x).map (Discrete.monoidalFunctor f) = vertices (f ∘ x) := by
  apply ext_discrete
  intro i j p
  change Discrete.mk (f ((x i)⁻¹*x j)) = Discrete.mk ((f (x i))⁻¹*f (x j))
  rw [map_mul,map_inv]

variable (D : Discrete G ⥤ M) [D.Monoidal]

/-- The 3-simplex of an action evaluated on a bar tuple. -/
def bar₃ (a b c : G) : MonoidalSimplex M 3 :=
  (vertices ![1,a,a*b,a*b*c]).map D

/-- The 4-simplex of an action evaluated on a bar tuple. -/
def bar₄ (a b c d : G) : MonoidalSimplex M 4 :=
  (vertices ![1,a,a*b,a*b*c,a*b*c*d]).map D

/-- The 5-simplex of an action evaluated on a bar tuple. -/
def bar₅ (a b c d e : G) : MonoidalSimplex M 5 :=
  (vertices ![1,a,a*b,a*b*c,a*b*c*d,a*b*c*d*e]).map D

/-- Change of the acting group, including changes of universe. -/
theorem bar₄_precomp (ι : H →* G) (a b c d : H) :
    bar₄ (Discrete.monoidalFunctor ι ⋙ D) a b c d = bar₄ D (ι a) (ι b) (ι c) (ι d) := by
  have h : (ι ∘ ![1,a,a*b,a*b*c,a*b*c*d]) =
      ![1,ι a,ι a*ι b,ι a*ι b*ι c,ι a*ι b*ι c*ι d] := by
    funext i
    fin_cases i <;> simp
  rw [bar₄, map_comp, map_vertices, h]
  rfl

theorem faces₄ (a b c d : G) :
    (bar₄ D a b c d).face 0 = bar₃ D b c d ∧
    (bar₄ D a b c d).face 1 = bar₃ D (a*b) c d ∧
    (bar₄ D a b c d).face 2 = bar₃ D a (b*c) d ∧
    (bar₄ D a b c d).face 3 = bar₃ D a b (c*d) ∧
    (bar₄ D a b c d).face 4 = bar₃ D a b c := by
  unfold bar₄ bar₃
  simp only [map_face]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply congrArg (map D)
  · apply face_vertices _ _ a
    intro i
    fin_cases i <;> simp [Fin.succAbove,mul_assoc]
  all_goals
    apply face_vertices _ _ 1
    intro i
    fin_cases i <;> simp [Fin.succAbove,mul_assoc]

theorem faces₅ (a b c d e : G) :
    (bar₅ D a b c d e).face 0 = bar₄ D b c d e ∧
    (bar₅ D a b c d e).face 1 = bar₄ D (a*b) c d e ∧
    (bar₅ D a b c d e).face 2 = bar₄ D a (b*c) d e ∧
    (bar₅ D a b c d e).face 3 = bar₄ D a b (c*d) e ∧
    (bar₅ D a b c d e).face 4 = bar₄ D a b c (d*e) ∧
    (bar₅ D a b c d e).face 5 = bar₄ D a b c d := by
  unfold bar₅ bar₄
  simp only [map_face]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply congrArg (map D)
  · apply face_vertices _ _ a
    intro i
    fin_cases i <;> simp [Fin.succAbove,mul_assoc]
  all_goals
    apply face_vertices _ _ 1
    intro i
    fin_cases i <;> simp [Fin.succAbove,mul_assoc]

end CatLib.MonoidalSimplex
