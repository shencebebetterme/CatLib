/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:10:23 +08:00
-/
import CatLib.TensorCategory.Center.Dominance
import CatLib.TensorCategory.Center.Diagonal

/-! Finiteness, the quotient map, and the scope of EGNO 7.13.8–11. -/

noncomputable section
open CategoryTheory CatLib

variable (k : Type*) [Field k] (C : Type*) [Category* C]

section
variable [FiniteMultitensorCategory k C]

example : FiniteAbelianCategory k (Center C) := CentralEnd.finiteAbelian k C
example : FiniteMultitensorCategory k (Center C) := CentralEnd.finiteMultitensor k C
example : Σ I : C ⥤ Center C, Center.forget C ⊣ I := CentralEnd.finiteAdjunction k C

example (T : BimoduleFunctor C C C C) :
    Limits.PreservesFiniteColimits T.toFunctor := (BimoduleFunctor.regular_exact T).2

end

section
variable [FiniteTensorCategory k C]

example : FiniteTensorCategory k (Center C) := CentralEnd.finiteTensor k C

example (split : IsSplit k C) (V : C) : ∃ (Z : Center C) (p : Z.1 ⟶ V), Epi p :=
  CentralEnd.exists_central_epi k split V

example [IsAlgClosed k] : IsDominant (Center.forget C) := CentralEnd.dominant_forget k
end

#print axioms rightDualEquivalence
#print axioms FiniteAbelianCategory.ofInjectiveCoseparator
#print axioms CentralEnd.finiteAdjunction
#print axioms CentralEnd.finiteAbelian
#print axioms CentralEnd.finiteMultitensor
#print axioms CentralEnd.finiteTensor
#print axioms BimoduleFunctor.regular_exact
#print axioms CentralEnd.epi_evaluation_unit
#print axioms CentralEnd.exists_central_epi
#print axioms CentralEnd.epi_counit
#print axioms CentralEnd.dominant_forget
