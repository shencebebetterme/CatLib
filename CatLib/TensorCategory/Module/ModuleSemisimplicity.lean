/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 22:20:14 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.MonadAlgebras
public import CatLib.CategoryTheory.Monoidal.Duality.TensorAdjoints
public import CatLib.TensorCategory.Module.SeparableAlgebra
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing
public import CatLib.CategoryTheory.Abelian.FiniteLength

/-! # Semisimplicity over a separable algebra

The forgetful functor is faithful and exact. Hence the finite length of
the underlying object bounds the length of a module. A bimodule section of
multiplication makes every module a retract of a free projective module.
Together these facts give finite direct sums of simple modules.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory

namespace RightModules
variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  (A : C) [MonObj A]

instance : ((rightModuleMonad A) : C ⥤ C).Additive := inferInstanceAs (tensorRight A).Additive
end RightModules

variable {C : Type*} [Category* C] [Abelian C]

/-- Finite semisimplicity passes to algebras for an additive, right-exact,
separable monad on a finite semisimple abelian category. -/
theorem MonadSeparation.semisimple (k : Type*) [Field k] [Linear k C] [FiniteAbelianCategory k C]
    {T : Monad C} [(T : C ⥤ C).Additive] [PreservesFiniteColimits (T : C ⥤ C)]
    (s : MonadSeparation T) (ss : ∀ X : C, IsFiniteSemisimple X) (R : T.Algebra) :
    IsFiniteSemisimple R := by
  have proj (Q : T.Algebra) : Projective Q := by
    let := T.adj.map_projective Q.A (projective_of_semisimple ss Q.A)
    exact (s.freeRetract Q).projective
  exact semisimple_of_split_sequences (fun S hs _ => by
    let := proj S.X₃
    exact ⟨hs.splittingOfProjective⟩) (HasFiniteLength.of_faithful_exact k T.forget R)

namespace RightModules
variable [MonoidalCategory C] [MonoidalPreadditive C] (A : C) [MonObj A]

instance [PreservesFiniteColimits (tensorRight A)] :
    PreservesFiniteColimits ((rightModuleMonad A) : C ⥤ C) :=
  inferInstanceAs (PreservesFiniteColimits (tensorRight A))

/-- Over a separable algebra in a finite semisimple tensor category, every
internal right module is a finite direct sum of simple right modules. -/
theorem semisimple (k : Type*) [Field k] [Linear k C] [FiniteAbelianCategory k C]
    [PreservesFiniteColimits (tensorRight A)] (ss : ∀ X : C, IsFiniteSemisimple X)
    (sep : IsSeparableAlgebraObject A) (R : RightModules A) : IsFiniteSemisimple R := by
  obtain ⟨s, hs, split⟩ := sep
  exact (rightModuleSeparation s hs split).semisimple k ss R

end RightModules

/-- In particular, separable algebras in fusion categories have semisimple
right module categories. Rigidity supplies preservation of coequalizers. -/
theorem RightModules.semisimple_of_fusion (k : Type*) [Field k] {D : Type*} [Category* D]
    [FusionCategory k D] {A : D} [MonObj A] (sep : IsSeparableAlgebraObject A)
    (R : RightModules A) : IsFiniteSemisimple R :=
  RightModules.semisimple A k (IsMultifusionCategory.semisimple (k := k)) sep R

end CatLib
