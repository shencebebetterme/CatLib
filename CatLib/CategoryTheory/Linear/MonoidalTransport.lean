/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:44:12 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Transfer
public import Mathlib.CategoryTheory.Monoidal.Transport

/-! # Linear structure on a transported tensor category

Open the scope `CatLib.LinearTransport` to pull addition and scalars
back to `Monoidal.Transported e` along the inverse equivalence.
The original category on the target is left untouched.
-/

@[expose] public section
noncomputable section
namespace CatLib.LinearTransport
open CategoryTheory Monoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  [Preadditive C] (e : C ≌ D)

scoped instance preadditive : Preadditive (Transported e) :=
  Preadditive.ofFullyFaithful (equivalenceTransported e).fullyFaithfulInverse

scoped instance inverse_additive : (equivalenceTransported e).inverse.Additive :=
  (equivalenceTransported e).fullyFaithfulInverse.additive_ofFullyFaithful

scoped instance symm_functor_additive : (equivalenceTransported e).symm.functor.Additive :=
  inverse_additive e

scoped instance functor_additive : (equivalenceTransported e).functor.Additive :=
  (equivalenceTransported e).symm.inverse_additive

variable (k : Type*) [Semiring k] [Linear k C]

scoped instance linear : Linear k (Transported e) :=
  linearOfFullyFaithful k (equivalenceTransported e).inverse (equivalenceTransported e).fullyFaithfulInverse

scoped instance inverse_linear : (equivalenceTransported e).inverse.Linear k :=
  linearFunctor_ofFullyFaithful k (equivalenceTransported e).inverse (equivalenceTransported e).fullyFaithfulInverse

scoped instance symm_functor_linear : (equivalenceTransported e).symm.functor.Linear k :=
  inverse_linear e k

scoped instance functor_linear : (equivalenceTransported e).functor.Linear k :=
  Equivalence.inverseLinear (R := k) (equivalenceTransported e).symm

end CatLib.LinearTransport
