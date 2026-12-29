/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:54:40 +08:00
-/
import CatLib.FusionCategory.Resize
import CatLib.FusionCategory.Deligne.Small

/-! # Linear transport and Deligne products in independent universes -/

open CategoryTheory MonoidalCategory CatLib
open scoped CatLib.LinearTransport

universe v w

section
variable (k : Type w) [Field k] {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Linear k C] [MonoidalCategory C] (e : C ≌ D)

example : Linear k (Monoidal.Transported e) := inferInstance
example : (Monoidal.equivalenceTransported e).functor.Linear k := inferInstance
example : (Monoidal.equivalenceTransported e).inverse.Linear k := inferInstance
end

section
variable (k : Type w) [Field k] {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Linear k C] [MonoidalCategory C]

-- Pulling back scalars does not require semisimplicity.
example [TensorCategory k D] (e : C ≌ D) [e.functor.Linear k] [e.functor.Monoidal] :
    Function.Bijective (algebraMap k (End (𝟙_ C))) :=
  unit_scalars_of_equivalence k e

-- A choice of duals on the source survives transport definitionally.
example [r : RigidCategory C] [FusionCategory k D] (e : C ≌ D)
    [e.functor.Additive] [e.functor.Linear k] [e.functor.Monoidal] :
    (FusionCategory.ofEquivalenceWithRigid k e).rigid = r := rfl
end

#print axioms CatLib.unit_scalars_of_equivalence
#print axioms CatLib.FusionCategory.ofEquivalenceWithRigid

example (k : Type w) [Field k] [IsAlgClosed k] (C D : Type v) [Category.{v} C] [Category.{v} D]
    [MultifusionCategory k C] [MultifusionCategory k D] :
    ∃ (E : Type v) (_ : Category.{v} E) (_ : MultifusionCategory k E)
      (J : C × D ⥤ E) (_ : J.Monoidal), TensorCategory.IsDeligneProduct k J :=
  exists_multifusionDeligne k C D

#print axioms CatLib.IsMultifusionCategory.ofMonoidalEquivalence
#print axioms CatLib.IsFusionCategory.ofMonoidalEquivalence
#print axioms CatLib.MultifusionCategory.exists_standard_model
#print axioms CatLib.exists_multifusionDeligne
