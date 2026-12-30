/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:09:46 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.OppositeLinear
public import CatLib.CategoryTheory.Monoidal.ReverseFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Adjunction.Limits

/-! # Additivity, linearity and exactness under simultaneous tensor reversal -/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalOpposite Limits

variable {C D : Type*} [Category* C] [Category* D]

variable (F : C ⥤ D) (e : C ≌ D)

instance [PreservesFiniteLimits F] : PreservesFiniteLimits (reversedFunctor F) := by
  unfold reversedFunctor
  infer_instance

instance [PreservesFiniteColimits F] : PreservesFiniteColimits (reversedFunctor F) := by
  unfold reversedFunctor
  infer_instance

variable [Preadditive C] [Preadditive D]

instance (A : Type*) [Category* A] [Preadditive A] : (unmopEquiv A).functor.Additive :=
  inferInstanceAs (unmopFunctor A).Additive

instance (A : Type*) [Category* A] [Preadditive A] : (mopEquiv A).functor.Additive :=
  inferInstanceAs (mopFunctor A).Additive

instance [F.Additive] : (reversedFunctor F).Additive := by
  unfold reversedFunctor
  infer_instance

instance [e.functor.Additive] : (reversedEquivalence e).functor.Additive :=
  inferInstanceAs (reversedFunctor e.functor).Additive

variable {k : Type*} [Semiring k] [Linear k C] [Linear k D]
instance (A : Type*) [Category* A] [Preadditive A] [Linear k A] :
    (unmopEquiv A).functor.Linear k :=
  inferInstanceAs ((unmopFunctor A).Linear k)

instance (A : Type*) [Category* A] [Preadditive A] [Linear k A] :
    (mopEquiv A).functor.Linear k :=
  inferInstanceAs ((mopFunctor A).Linear k)

instance [F.Linear k] : (reversedFunctor F).Linear k := by
  unfold reversedFunctor
  infer_instance

instance [e.functor.Linear k] : (reversedEquivalence e).functor.Linear k :=
  inferInstanceAs ((reversedFunctor e.functor).Linear k)

end CatLib
