/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:41:30 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Algebra
public import CatLib.TensorCategory.Deequivariantization.Recovery
public import CatLib.TensorCategory.ExactSequence.Central.UnitComparison

/-! # Comparison with modules over the induced central algebra -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Category
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
universe v
namespace TensorFunctor
open Limits
section
variable {E M : Type*} [Category.{v} E] [Category.{v} M] [MonoidalCategory E]
    [MonoidalCategory M] [RigidCategory E] [Abelian M]
    {G : E ⥤ M} [G.Monoidal] {U : M ⥤ E} (b : G ⊣ U)

/-- No semisimplicity is needed when the faithful right adjoint is exact. -/
theorem modules_equivalence [U.Faithful] [PreservesFiniteColimits U] :
    (modules b).IsEquivalence := by
  let := leftAction G
  let h := unitInternalHom b
  let := Functor.Faithful.of_iso (unitInternalHomIso b).symm
  let := preservesFiniteColimits_of_natIso (unitInternalHomIso b).symm
  let : (rawModules b).IsEquivalence := (ModuleInternalHom.reconstructionOfFaithful h).isEquivalence_functor
  exact Functor.isEquivalence_of_iso (modulesIso b).symm

end
end TensorFunctor
end CatLib
