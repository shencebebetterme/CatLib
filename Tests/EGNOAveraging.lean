/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:20:30 +08:00
-/
import CatLib.FusionCategory.SubcategoryAveraging

open CategoryTheory MonoidalCategory CatLib CatLib.ClosedSimpleClasses

#print axioms Semisimple.isotypicProjector_eq_traceDualBasis
#print axioms Semisimple.averaging_local
#print axioms partialTraceAverage_eq_unit

noncomputable example {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [FusionCategory k C]
    (S : ClosedSimpleClasses k C) (ψ : 𝟭 C ≅ doubleDual C) (V : C)
    (β : S.property.ι ⋙ tensorRight V ≅ S.property.ι ⋙ tensorRight V) (U : S.Category) :
    letI := SimpleClass.fintype k C
    S.partialTraceAverage ψ β.hom U =
      U.obj ◁ ((λ_ V).inv ≫ S.partialTraceAverage ψ β.hom (𝟙_ S.Category) ≫ (λ_ V).hom) := by
  let := SimpleClass.fintype k C
  exact S.partialTraceAverage_eq_unit ψ β.hom U
