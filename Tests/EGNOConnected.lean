/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:14:47 +08:00
-/
import CatLib.HopfAlgebra.Connected
import CatLib.HopfAlgebra.EnvelopingInjection

/-! Regression tests for the connected induction step in EGNO 5.10.2. -/

open CatLib.Primitive Bialgebra Coalgebra TensorProduct
universe u v
variable (k : Type u) [Field k] {H : Type v} [Ring H] [Bialgebra k H]

example {z : H} (hz : reducedComul k z ∈ LinearMap.range
    (mapIncl (primitiveAlgebra k H).toSubmodule (primitiveAlgebra k H).toSubmodule)) :
    reducedComul k (removeCounit k z) ∈
      LinearMap.range (mapIncl (augmentationPart k H) (augmentationPart k H)) :=
  reducedComul_removeCounit_mem k hz

variable [CharZero k] [IsCocomm k H]

example {z : H} (hz : comul z - (1 ⊗ₜ[k] z + z ⊗ₜ[k] 1) ∈ LinearMap.range
    (mapIncl (primitiveAlgebra k H).toSubmodule (primitiveAlgebra k H).toSubmodule)) :
    z ∈ Algebra.adjoin k {x : H | IsPrimitiveElem k x} :=
  mem_primitiveAlgebra_of_reducedComul k (z := z) hz

/-- The image of the canonical map U(Prim H) → H is closed under this induction step. -/
example {z : H} (hz : reducedComul k z ∈ LinearMap.range
    (mapIncl (primitiveEnvelopingMap k H).toAlgHom.range.toSubmodule
      (primitiveEnvelopingMap k H).toAlgHom.range.toSubmodule)) :
    z ∈ (primitiveEnvelopingMap k H).toAlgHom.range := by
  rw [primitiveEnvelopingMap_range] at hz ⊢
  exact mem_primitiveAlgebra_of_reducedComul k hz

#print axioms CatLib.Primitive.wordPart_le
#print axioms CatLib.Primitive.exists_mem_pairWords
#print axioms CatLib.Primitive.mul_mem_primitiveAlgebra
#print axioms CatLib.Primitive.doubling_leading
#print axioms CatLib.Primitive.pairDoubling_reducedComul
#print axioms CatLib.Primitive.pairDoubling_leading
#print axioms CatLib.Primitive.removeCounit_reducedComul
#print axioms CatLib.Primitive.reducedComul_removeCounit_mem
#print axioms CatLib.Primitive.mem_primitiveAlgebra_of_mem_pairWords
#print axioms CatLib.Primitive.mem_primitiveAlgebra_of_reducedComul_aug
#print axioms CatLib.Primitive.mem_primitiveAlgebra_of_reducedComul
