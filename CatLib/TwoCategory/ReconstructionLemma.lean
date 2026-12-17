/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:41:17 +08:00
-/
module

public import CatLib.TensorCategory.Module.Reconstruction

/-! # Reconstruction from epimorphic evaluations

For an action on a semisimple abelian category, epimorphic evaluations
give faithfulness of the internal Hom. Semisimplicity makes it right
exact, so the comparison is a module equivalence by Beck's theorem.
See EGNO, *Tensor Categories*, §7.10.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits ModuleInternalHom

universe v u u'
variable {C : Type u} {M : Type u'} [Category.{v} C] [MonoidalCategory C]
  [Category.{v} M] [MonoidalLeftAction C M] [RightRigidCategory C] [Abelian C] [Abelian M]
  {m : M} {H : M → C}

/-- Reconstruct a semisimple module category from an object `m` whose
internal Hom evaluations are epimorphisms. The comparison sends `n` to
`[m,n]` with its action by precomposition. -/
def reconstructionOfEpiEval (h : ∀ n, ModuleInternalHom C m n (H n))
    (ss : ∀ n : M, IsFiniteSemisimple n) [∀ n, Epi (h n).eval] :
    ModuleEquivalence C M (RightModules (ModuleInternalHom.endAlgebra (h m)).X) := by
  letI : ∀ n : M, Projective n := projective_of_semisimple ss
  letI := faithful_of_epi_eval h
  letI := (exact_of_all_projective (ModuleInternalHom.functor h)).2
  exact { toModuleFunctor := comparisonModuleFunctor h
          isEquivalence := (reconstructionOfFaithful h).isEquivalence_functor }

end CatLib.TwoCategory
