/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:32:08 +08:00
-/
import CatLib.TensorCategory.Extension.ComparisonDefect

/-! # Reflecting scalar pentagons and comparing fourth obstructions -/

open CategoryTheory CatLib TensorReassociation

universe u
variable {C H : Type*} [Category* C] [Category* H]
    {A : TensorReassociation C} {D : TensorReassociation H} {F : C ⥤ H}
    (p : A.Comparison D F) [Preadditive C] [Preadditive H]
    {k G : Type u} [Field k] [Group G] [Linear k C] [Linear k H] [F.Linear k]

include p

example (W X Y Z : C) (s : k) (h : A.longPath W X Y Z = s • A.shortPath W X Y Z) :
    D.longPath (F.obj W) (F.obj X) (F.obj Y) (F.obj Z) =
      s • D.shortPath (F.obj W) (F.obj X) (F.obj Y) (F.obj Z) :=
  (p.map_scalar_pentagon_iff W X Y Z s).mp (congrArg F.map h)

variable [F.Faithful] {S : A.GradedStructure k G} {T : D.GradedStructure k G}
    (grade : ∀ X, T.grade (F.obj X) = S.grade X)
    {ω η : G → G → G → G → kˣ}

example (W X Y Z : C) (s : kˣ)
    (h : D.longPath (F.obj W) (F.obj X) (F.obj Y) (F.obj Z) =
      s • D.shortPath (F.obj W) (F.obj X) (F.obj Y) (F.obj Z)) :
    A.longPath W X Y Z = s • A.shortPath W X Y Z :=
  p.scalar_pentagon W X Y Z s h

include grade

example (h : T.HasDefect η) : S.HasDefect η := p.hasDefect grade h

example (hA : S.HasDefect ω) (hD : T.HasDefect η) : ω = η := p.defect_eq grade hA hD

example (hA : S.HasDefect ω) (hD : T.HasDefect η) :
    hA.obstruction₄ = hD.obstruction₄ := p.obstruction₄_eq grade hA hD

#print axioms Comparison.longPath_square
#print axioms Comparison.shortPath_square
#print axioms Comparison.scalar_pentagon_iff
#print axioms Comparison.hasDefect
#print axioms Comparison.defect_eq
#print axioms Comparison.obstruction₄_eq
