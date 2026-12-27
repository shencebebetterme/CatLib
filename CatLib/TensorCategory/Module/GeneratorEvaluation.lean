/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:13:09 +08:00
-/
module

public import CatLib.TensorCategory.Module.FiniteFunctorCategory
public import CatLib.TensorCategory.Module.FunctorCokernel
public import CatLib.CategoryTheory.Abelian.FiniteLeftAdjoint

/-! # Evaluating a module functor on a projective generator

Present the source by the internal endomorphism algebra of the chosen
generator. Evaluation becomes the forgetful functor from modules with
an extra left action and therefore preserves finite limits. No exact
module action hypothesis is needed.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.RightExactModuleFunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits ModuleInternalHom
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
universe u v w z

variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    (N : Type z) [Category.{v} N] [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction C N] [LinearModuleCategory C N k]

/-- The evaluation functor at a projective separator preserves finite limits. -/
theorem evaluation_leftExact_of_separator (m : M) [Projective m] (sep : IsSeparator m) :
    PreservesFiniteLimits (evaluation k C N m) := by
  choose H rep using fun n : M => exists_rep (C := C) k m n
  let t := fun n => (rep n).some
  let := preservesFiniteColimits_of_projective t
  let A := endAlgebra (t m)
  let S := reconstructionOfGenerator t (generator_of_separator t sep)
  let e : m ≅ S.inverse.toFunctor.obj (RightModules.regular A.X) :=
    (S.toFunctor.asEquivalence.unitIso.app m) ≪≫
      S.inverse.toFunctor.mapIso (comparisonGeneratorIso t)
  obtain ⟨B, ⟨T⟩⟩ := exists_moduleEquivalence_of_finite (C := C) (M := N) k
  let : S.toFunctor.Linear k := ModuleFunctor.linearOfAction k S.toModuleFunctor
  let : T.toFunctor.Linear k := ModuleFunctor.linearOfAction k T.toModuleFunctor
  let G := (ModuleFunctor.congrExact S T k).functor ⋙ (evaluate k A B).functor ⋙
    Monad.forget (leftActionMonad (RightModules B.X) A.X)
  let i : evaluation k C N m ⋙ T.toFunctor ≅ G :=
    NatIso.ofComponents (fun F => T.toFunctor.mapIso (F.obj.toFunctor.mapIso e)) (by
      intro F F' f
      exact (T.toFunctor.map_comp _ _).symm.trans
        ((congrArg T.toFunctor.map (f.hom.hom.naturality e.hom).symm).trans
          (T.toFunctor.map_comp _ _)))
  let : PreservesFiniteLimits G := by unfold G; infer_instance
  let : PreservesFiniteLimits (evaluation k C N m ⋙ T.toFunctor) :=
    preservesFiniteLimits_of_natIso i.symm
  exact preservesFiniteLimits_of_reflects_of_preserves _ T.toFunctor

end CatLib.RightExactModuleFunctor
