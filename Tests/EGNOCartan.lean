/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:02:57 +08:00
-/
import CatLib.TensorCategory.CartanDegenerate

/-! EGNO 6.6.1 uses a natural isomorphism, without any compatibility
with tensor products, over an algebraically closed field of any characteristic. -/

noncomputable section
open CatLib CategoryTheory
open scoped Classical

variable (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FiniteTensorCategory k C]

example :
    letI : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
    letI := Fintype.ofFinite (SimpleClass C)
    let P := SimpleProjectiveCovers.choose k C
    (¬ ∀ X : C, IsFiniteSemisimple X) → Nonempty (𝟭 C ≅ doubleDual C) →
      ((P.cartan k).map (Nat.castRingHom k)).det = 0 :=
  FiniteTensorCategory.cartanDegenerate k

#print axioms CatLib.leftQuantumTrace_projective_eq_zero
#print axioms CatLib.leftQuantumTrace_unit_ne_zero
#print axioms CatLib.leftQuantumTrace_sum_factors
#print axioms CatLib.SimpleProjectiveCovers.cartan_mulVec_leftQuantumTrace
#print axioms CatLib.SimpleProjectiveCovers.cartan_det_eq_zero
#print axioms CatLib.FiniteTensorCategory.cartanDegenerate
