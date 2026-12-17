/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:59:23 +08:00
-/
import CatLib.HopfAlgebra.Primitive.Symmetric
import CatLib.HopfAlgebra.Primitive.Enveloping

open Bialgebra Coalgebra
variable (k : Type*) [Field k] [CharZero k]

section Symmetric
variable (V : Type*) [AddCommGroup V] [Module k V]

example (p : SymmetricAlgebra k V) :
    IsPrimitiveElem k p ↔ ∃! x, SymmetricAlgebra.ι k V x = p := by
  rw [SymmetricAlgebra.isPrimitiveElem_iff]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, hx, fun _ hy =>
    SymmetricAlgebra.ι_injective k V (hy.trans hx.symm)⟩, ExistsUnique.exists⟩

example (x : V) : (SymmetricAlgebra.primitiveEquiv k V x).val = SymmetricAlgebra.ι k V x := rfl

end Symmetric

section Enveloping
variable (L : Type*) [LieRing L] [LieAlgebra k L]

example (x : UniversalEnvelopingAlgebra k L) :
    IsPrimitiveElem k x ↔ ∃ a : L, UniversalEnvelopingAlgebra.ι k a = x :=
  UniversalEnvelopingAlgebra.isPrimitiveElem_iff k L x

example (x y : L) :
    (UniversalEnvelopingAlgebra.primitiveEquiv k L ⁅x, y⁆).val =
      UniversalEnvelopingAlgebra.ι k x * UniversalEnvelopingAlgebra.ι k y -
      UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k x :=
  UniversalEnvelopingAlgebra.primitiveEquiv_lie k L x y

end Enveloping

#print axioms CatLib.Primitive.commutator_mem_words
#print axioms CatLib.Primitive.insert_leading
#print axioms CatLib.Primitive.lower_degree
#print axioms CatLib.Primitive.mem_of_mem_adjoin
#print axioms SymmetricAlgebra.primitiveEquiv
#print axioms UniversalEnvelopingAlgebra.isPrimitiveElem_iff
#print axioms UniversalEnvelopingAlgebra.primitive_eq_range
#print axioms UniversalEnvelopingAlgebra.primitiveEquiv
#print axioms UniversalEnvelopingAlgebra.primitiveEquiv_lie
