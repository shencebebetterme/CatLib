/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:12:46 +08:00
-/
import CatLib.TensorCategory.Distinguished.Basic

/-! The projective multiplicity calculation at the start of EGNO §6.4. -/

open CategoryTheory MonoidalCategory CatLib

universe u v w
variable (k : Type u) [Field k] (C : Type v) [Category.{w} C] [FiniteTensorCategory k C]

include k in
example : ∃ D : C, IsDistinguishedObject D :=
  exists_distinguishedObject k C

variable {C} {D E : C}

include k in
example (hD : IsDistinguishedObject D) (hE : IsDistinguishedObject E) : Nonempty (D ≅ E) :=
  hD.nonempty_iso k hE

example [IsAlgClosed k] (hD : IsDistinguishedObject D) (T : C) [Projective T] :
    Module.finrank k (T ⟶ D) = Module.finrank k (𝟙_ C ⟶ T) :=
  hD.finrank_hom k T

#print axioms CatLib.projective_leftDual
#print axioms CatLib.indecomposable_rightDual
#print axioms CatLib.indecomposable_leftDual
#print axioms CatLib.isProjectiveCover_of_indecomposable
#print axioms CatLib.IsProjectiveCover.simple_iso
#print axioms CatLib.IsProjectiveCover.finrank_hom_of_indecomposable
#print axioms CatLib.exists_distinguishedObject
#print axioms CatLib.IsDistinguishedObject.nonempty_iso
#print axioms CatLib.IsDistinguishedObject.finrank_hom_of_indecomposable
#print axioms CatLib.IsDistinguishedObject.finrank_hom
