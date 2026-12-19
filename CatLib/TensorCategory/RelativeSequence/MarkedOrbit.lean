/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:09:50 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.SliceTranslations
public import CatLib.TensorCategory.RelativeSequence.Induction
public import CatLib.TensorCategory.Module.InducedRestriction

/-! # The marked slice detects the dual of the middle category -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] endofunctorMonoidalCategory

set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {T : DeligneTensorProduct.{v,max (v+1) l} k C M N}
omit [IsAlgClosed k] [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] [i.Additive]
    [IsTensorFunctor k i] [LinearModuleCategory A M k] [LinearModuleCategory B N k] in
def markedSlice (j : letI := RestrictAction.action i N; (slice T).LeftLinear A) :
    letI := RestrictAction.action i N
    RightExactModuleFunctor A M N k := by
  letI := RestrictAction.action i N
  exact ⟨{ toFunctor := slice T, linear := j },T.tensor.property.2 _⟩


variable [i.Full] (h : Closed i T) (tb : TransitiveAction B N) (nz : ∃ m : M, ¬ IsZero m)
    (lin : letI := RestrictAction.action i N; (slice T).LeftLinear A)

include h tb nz in
/-- For a closed kernel and a transitive middle action, the induction
equivalence is universal for module functors into every finite linear target. -/
theorem marked_restriction (P : Type u) [Category.{v} P] [Abelian P] [Linear k P]
    [MonoidalLeftAction B P] [LinearModuleCategory B P k] :
    letI := RestrictAction.action i P
    (InducedModule.restriction i (markedSlice (i := i) (T := T) lin) (P := P)).IsEquivalence := by
  let := RestrictAction.right i B
  exact InducedModule.equivalence i _ (induction i T lin h tb nz).universal

include h tb nz in
/-- An endofunctor is determined on the unit slice, with its full
A-module structure. Every right exact A-linear functor extends. -/
theorem marked_orbit :
    (ExtensionLift.orbit i (markedSlice (i := i) (T := T) lin)).IsEquivalence := by
  let := RestrictAction.action i N
  let := marked_restriction h tb nz lin N
  let : (unmopFunctor (RightExactModuleFunctor B N N k)).IsEquivalence :=
    (unmopEquiv _).isEquivalence_functor
  exact (inferInstance : (unmopFunctor _ ⋙
    InducedModule.restriction i (markedSlice (i := i) (T := T) lin) (P := N)).IsEquivalence)

end CatLib.RelativeSequence
