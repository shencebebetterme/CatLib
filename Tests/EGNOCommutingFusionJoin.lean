/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:50:59 +08:00
-/
import CatLib.FusionCategory.Dimension.Join

open CategoryTheory MonoidalCategory CatLib
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)] (S T : ClosedSimpleClasses k C)

example (h : ∀ i j : SimpleClass C, S.mem i → T.mem j → Nonempty (i.rep ⊗ j.rep ≅ j.rep ⊗ i.rep)) :
    S.fpDim * T.fpDim = (S ⊔ T).fpDim * (S ⊓ T).fpDim :=
  S.fpDim_mul_eq_sup_mul_inf_of_commute T h

#print axioms CatLib.ClosedSimpleClasses.mem_sup_iff_product_of_commute
#print axioms CatLib.ClosedSimpleClasses.fpDim_mul_eq_sup_mul_inf_of_commute
#print axioms CatLib.ClosedSimpleClasses.fpDim_mul_eq_sup_mul_inf

