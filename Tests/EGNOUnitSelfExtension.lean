/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:13:33 +08:00
-/
import CatLib.TensorCategory.UnitSelfExtension

/-! EGNO 4.4.1. Neither rigidity nor algebraic closedness is assumed. -/

open CategoryTheory MonoidalCategory Limits CatLib
universe u v w
variable (k : Type*) [Field k] [CharZero k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [RingCategory k C]
  [Simple (𝟙_ C)] [FiniteAbelianCategory k C]

include k in
example {V : C} (i : 𝟙_ C ⟶ V) (q : V ⟶ 𝟙_ C) (w : i ≫ q = 0)
    (h : (ShortComplex.mk i q w).ShortExact) : IsSplitEpi q :=
  UnitExtension.split k i q w h

include k in
example [HasExt.{w} C] (e : Abelian.Ext.{w} (𝟙_ C) (𝟙_ C) 1) : e = 0 :=
  (UnitExtension.subsingleton_ext_one k (C := C)).elim e 0

include k in
example :
    letI := HasExt.standard C
    ∀ e : Abelian.Ext.{max u v} (𝟙_ C) (𝟙_ C) 1, e = 0 :=
  UnitExtension.ext_one_eq_zero k

#print axioms UnitExtension.face_top
#print axioms UnitExtension.first_face
#print axioms UnitExtension.factors_bottom
#print axioms UnitExtension.first_derivative
#print axioms UnitExtension.factorial_coefficient
#print axioms UnitExtension.not_nilpotent
#print axioms UnitExtension.split_of_cover
#print axioms UnitExtension.split
#print axioms UnitExtension.subsingleton_ext_one
#print axioms UnitExtension.ext_one_eq_zero
