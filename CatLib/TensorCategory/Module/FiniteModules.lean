/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:35:46 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteMonadAlgebras
public import CatLib.CategoryTheory.Abelian.SemisimpleLength
public import CatLib.TensorCategory.Module.ModuleSemisimplicity

/-! # Finiteness of right modules over an algebra object

For an algebra A in a finite abelian monoidal category C, the free right
module G ⊗ A on a projective separator G is a projective separator of C_A
when tensoring with A is right exact. This needs neither a braiding on C
nor separability of A. See EGNO, *Tensor Categories*, §§1.8 and 7.8.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory

/-- If G is a finite direct sum of simples and a separator, every simple
is a composition factor of G. In particular SimpleClass C is finite. -/
theorem IsFiniteSemisimple.finite_simples_of_separator {C : Type*} [Category* C] [Abelian C]
    {G : C} (ss : IsFiniteSemisimple G) (sep : IsSeparator G) : Finite (SimpleClass C) :=
  ss.hasFiniteLength.finite_simples_of_separator sep

namespace RightModules
instance (k : Type*) [Semiring k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (A : C) [MonObj A] :
    ((rightModuleMonad A) : C ⥤ C).Linear k := inferInstanceAs (Functor.Linear k (tensorRight A))

variable (k : Type*) [Field k] {C : Type*} [Category* C]

/-- The Eilenberg–Moore category of the monad X ↦ X ⊗ A is finite abelian
whenever C is finite abelian and tensorRight A preserves finite colimits. -/
theorem finiteAbelian_of_preservesFiniteColimits [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [FiniteAbelianCategory k C] (A : C) [MonObj A] [PreservesFiniteColimits (tensorRight A)] :
    FiniteAbelianCategory k (RightModules A) :=
  MonadAlgebras.finiteAbelian k (rightModuleMonad A)

variable [FusionCategory k C]

/-- For any algebra A in a fusion category C, rigidity gives right exactness
of X ↦ X ⊗ A and hence finite abelianness of C_A. -/
theorem finiteAbelian (A : Mon C) : FiniteAbelianCategory k (RightModules A.X) :=
  finiteAbelian_of_preservesFiniteColimits k A.X

instance (A : C) [MonObj A] : LocallyFinite k (RightModules A) :=
  MonadAlgebras.locallyFinite k (rightModuleMonad A)

set_option linter.unusedVariables false in
/-- Finiteness of C_A for a separable algebra. The stronger result
`RightModules.finiteAbelian` applies to every algebra A. -/
theorem finiteAbelian_of_separable (A : C) [MonObj A] (sep : IsSeparableAlgebraObject A) :
    FiniteAbelianCategory k (RightModules A) :=
  finiteAbelian_of_preservesFiniteColimits k A

end RightModules
end CatLib
