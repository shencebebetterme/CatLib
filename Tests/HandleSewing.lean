import CatLib.TQFT.HandleSewing

/-! A single handle on the sphere with no extra labels and a self-sewn punctured torus. -/

open CategoryTheory MonoidalCategory CatLib CatLib.ModularFunctor
open scoped DirectSum
noncomputable section

variable (k : Type*) [Field k] (C : Type*) [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] [BraidedCategory C]

example :
    (⨁ i : SimpleClass C, block k C 0 [i.rep, (i.repᘁ : C)]) ≃ₗ[k] block k C 1 [] :=
  handleSewing k C 0 []

example (X : C) : Module.finrank k (block k C 2 [X]) =
    ∑ i : SimpleClass C, Module.finrank k (block k C 1 [X, i.rep, (i.repᘁ : C)]) :=
  handleSewing_finrank k C 1 [X]

example (f : block k C 1 []) :
    handleSewing k C 0 [] ((handleSewing k C 0 []).symm f) = f :=
  LinearEquiv.apply_symm_apply _ _

#print axioms CatLib.mappedBiproductComponents
#print axioms CatLib.ModularFunctor.handleSewing
#print axioms CatLib.ModularFunctor.handleSewing_lof
#print axioms CatLib.ModularFunctor.handleSewing_finrank
