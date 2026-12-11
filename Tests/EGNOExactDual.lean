import CatLib.TensorCategory.Module.ExactDual

open CatLib CategoryTheory MonoidalCategory

#check DualModuleCategory.finiteMultitensorOfExact

universe u v w
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k]

noncomputable example (exactM : IsExactModuleAction C M) :
    FiniteMultitensorCategory k (DualModuleCategory C M k) :=
  DualModuleCategory.finiteMultitensorOfExact k exactM

#print axioms CatLib.DualModuleCategory.finiteMultitensorOfExact
