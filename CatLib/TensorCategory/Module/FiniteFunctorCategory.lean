/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:44:20 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleAbelian
public import CatLib.TensorCategory.Module.Conjugation
public import CatLib.TensorCategory.Module.InternalGenerator

/-! # Finiteness of module functor categories (EGNO 7.11.6)

The two presentations come from projective separators. Evaluation on
the regular module identifies the functor category with left actions
on right modules. Applying the finite monad theorem twice implements
the free-bimodule argument on p. 155, including finiteness of the set
of simple objects.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
set_option backward.isDefEq.respectTransparency false
universe u v w z
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

namespace RightExactModuleFunctor

/-- Evaluate at the regular right module, with left A-action encoded by
the left action monad on right B-modules. -/
def evaluate (A B : Mon C) :
    RightExactModuleFunctor C (RightModules A.X) (RightModules B.X) k ≌
      LeftActionModules (RightModules B.X) A.X :=
  (tensorByBimodule.bimoduleEquivalence k A B).symm.trans (Bimodule.actionModuleEquivalence A B)

instance (A B : Mon C) : (evaluate k A B).functor.Linear k where
  map_smul f r := by apply Monad.Algebra.Hom.ext; apply Monad.Algebra.Hom.ext; rfl

variable [FiniteAbelianCategory k C]

/-- Free right modules and then free left modules on a projective
separator yield a projective separator for bimodules. -/
theorem finiteBimodules (A B : Mon C) :
    FiniteAbelianCategory k (LeftActionModules (RightModules B.X) A.X) := by
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k B.X
  exact MonadAlgebras.finiteAbelian k (leftActionMonad (RightModules B.X) A.X)

variable (C) (M : Type w) (N : Type z)
    [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    [Category.{v} N] [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction C N] [LinearModuleCategory C N k]

local notation "F" => RightExactModuleFunctor C M N k

/-- The two algebras need not coincide and need not be separable. -/
theorem exists_presentation :
    ∃ A B : Mon C, ∃ e : F ≌ LeftActionModules (RightModules B.X) A.X, e.functor.Linear k := by
  obtain ⟨A, ⟨S⟩⟩ := ModuleInternalHom.exists_moduleEquivalence_of_finite (C := C) (M := M) k
  obtain ⟨B, ⟨T⟩⟩ := ModuleInternalHom.exists_moduleEquivalence_of_finite (C := C) (M := N) k
  let : S.toFunctor.Linear k := ModuleFunctor.linearOfAction k S.toModuleFunctor
  let : T.toFunctor.Linear k := ModuleFunctor.linearOfAction k T.toModuleFunctor
  let e := ModuleFunctor.congrExact S T k
  exact ⟨A, B, e.trans (evaluate k A B),
    inferInstanceAs ((e.functor ⋙ (evaluate k A B).functor).Linear k)⟩

/-- The existing pointwise additive structure extends to an abelian category. -/
@[instance_reducible] def abelian : Abelian F := by
  let A := (exists_presentation k C M N).choose_spec
  let B := A.choose_spec
  let e := B.choose
  letI : HasFiniteProducts F := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  exact abelianOfEquivalence e.functor

/-- EGNO 7.11.6. For exact module categories all additive module functors
are exact by 7.6.9. The right-exact formulation also holds without the
projective action hypothesis on either finite module category. -/
theorem finiteAbelian :
    letI := abelian k C M N
    FiniteAbelianCategory k F := by
  let := abelian k C M N
  obtain ⟨A, B, e, he⟩ := exists_presentation k C M N
  let := finiteBimodules k A B
  exact FiniteAbelianCategory.ofLinearEquivalence k e

end RightExactModuleFunctor
end CatLib
