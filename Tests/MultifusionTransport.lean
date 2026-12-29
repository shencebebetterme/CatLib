/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:54:40 +08:00
-/
import CatLib.FusionCategory.Resize
import CatLib.FusionCategory.Deligne.Small

/-! # Linear transport and Deligne products in independent universes -/

open CategoryTheory CatLib
open scoped CatLib.LinearTransport

universe v w

section
variable (k : Type w) [Field k] {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Linear k C] [MonoidalCategory C] (e : C ≌ D)

example : Linear k (Monoidal.Transported e) := inferInstance
example : (Monoidal.equivalenceTransported e).functor.Linear k := inferInstance
example : (Monoidal.equivalenceTransported e).inverse.Linear k := inferInstance
end

example (k : Type w) [Field k] [IsAlgClosed k] (C D : Type v) [Category.{v} C] [Category.{v} D]
    [MultifusionCategory k C] [MultifusionCategory k D] :
    ∃ (E : Type v) (_ : Category.{v} E) (_ : MultifusionCategory k E)
      (J : C × D ⥤ E) (_ : J.Monoidal), TensorCategory.IsDeligneProduct k J :=
  exists_multifusionDeligne k C D

#print axioms CatLib.IsMultifusionCategory.ofMonoidalEquivalence
#print axioms CatLib.IsFusionCategory.ofMonoidalEquivalence
#print axioms CatLib.MultifusionCategory.exists_standard_model
#print axioms CatLib.exists_multifusionDeligne
