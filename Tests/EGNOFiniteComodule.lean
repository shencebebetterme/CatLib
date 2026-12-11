import CatLib.HopfAlgebra.FiniteComodule

open CategoryTheory CatLib

noncomputable section

variable (k : Type*) [Field k] (C : Type*) [AddCommGroup C] [Module k C] [Coalgebra k C]

example : Abelian (FiniteRightComodule k C) := inferInstance
example : Abelian (FiniteLeftComodule k C) := inferInstance
example : LocallyFinite k (FiniteRightComodule k C) := inferInstance
example : LocallyFinite k (FiniteLeftComodule k C) := inferInstance
example [FiniteDimensional k C] : FiniteAbelianCategory k (FiniteRightComodule k C) := inferInstance
example [FiniteDimensional k C] : FiniteAbelianCategory k (FiniteLeftComodule k C) := inferInstance

#print axioms finiteRational.locallyFinite
#print axioms finiteRational.finiteAbelian
#print axioms finiteRational.iff_coact
#print axioms finiteRational.intertwiner_iff
#print axioms FiniteRightComodule.coaction
#print axioms FiniteLeftComodule.coaction
#print axioms RightCoaction.toFiniteRightComodule
#print axioms LeftCoaction.toFiniteLeftComodule
