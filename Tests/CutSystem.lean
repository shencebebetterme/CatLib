import CatLib.TQFT.CutSystem

/-! Sew two handles with one remaining label, retaining the order of all four seam ends. -/

open CategoryTheory MonoidalCategory CatLib CatLib.ModularFunctor
open scoped DirectSum Classical
noncomputable section

variable (k : Type*) [Field k] (C : Type*) [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] [BraidedCategory C]

example (i j : SimpleClass C) :
    handleLabels (Fin.cons i (Fin.cons j (Fin.elim0 : Fin 0 → SimpleClass C))) =
      [i.rep, (i.repᘁ : C), j.rep, (j.repᘁ : C)] := by simp

example (X : C) :
    (⨁ I : Fin 2 → SimpleClass C, block k C 0 ([X] ++ handleLabels I)) ≃ₗ[k]
      block k C 2 [X] :=
  allHandleSewing k C 2 [X]

example (g : ℕ) (L : List C) (f : block k C g L) :
    allHandleSewing k C g L ((allHandleSewing k C g L).symm f) = f :=
  LinearEquiv.apply_symm_apply _ _

example : Module.finrank k (block k C 2 []) =
    ∑ I : Fin 2 → SimpleClass C, Module.finrank k (block k C 0 (handleLabels I)) :=
  allHandleSewing_finrank k C 2 []

#print axioms CatLib.ModularFunctor.tupleDirectSum
#print axioms CatLib.ModularFunctor.allHandleSewing
#print axioms CatLib.ModularFunctor.allHandleSewing_finrank
