/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:58:53 +08:00
-/
import CatLib.TensorCategory.Center.Adjunction

/-! The center adjunction requires only rigidity and the universal family. -/

noncomputable section

open CategoryTheory MonoidalCategory CatLib

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  (E : C → C) (ev : ∀ V : C, tensorLeft (E V) ⟶ tensorRight V)
  (bij : ∀ V A : C, Function.Bijective (fun f : A ⟶ E V => (tensoringLeft C).map f ≫ ev V))

example : Center.forget C ⊣ (CentralEnd.adjunction E ev bij).1 :=
  (CentralEnd.adjunction E ev bij).2

example (V : C) : ((CentralEnd.adjunction E ev bij).1.obj V).1 = E V := rfl

example (V : C) :
    (CentralEnd.adjunction E ev bij).2.counit.app V =
      (ρ_ (E V)).inv ≫ (ev V).app (𝟙_ C) ≫ (λ_ V).hom :=
  CentralEnd.adjunction_counit E ev bij V

example {I : C ⥤ Center C} (a : Center.forget C ⊣ I) (V : C) :
    IsIso (CentralEnd.inductionComparison (CentralEnd.ofBijective E ev bij) a V) :=
  CentralEnd.inductionComparison_isIso _ a V

#print axioms CatLib.CentralEnd.adjunction
#print axioms CatLib.CentralEnd.adjunction_obj
#print axioms CatLib.CentralEnd.adjunction_counit
#print axioms CatLib.CentralEnd.inductionComparison_isIso
