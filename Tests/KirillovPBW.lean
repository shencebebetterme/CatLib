/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 17:15:04 +08:00
-/
import CatLib.LieTheory.EnvelopingAlgebra.Commutator
import CatLib.LieTheory.EnvelopingAlgebra.Factorization

open CatLib.LieTheory
open scoped TensorProduct

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

example {n : ℕ} (b : Module.Basis (Fin n) K L) (p : ℕ) :
    FilteredPBW K L b p := filteredPBW b p

example [FiniteDimensional K L] (A B : LieSubalgebra K L)
    (h : IsCompl A.toSubmodule B.toSubmodule)
    (x : UniversalEnvelopingAlgebra K A) (y : UniversalEnvelopingAlgebra K B) :
    envelopingFactorization A B h (x ⊗ₜ[K] y) =
      envelopingInclusion A x * envelopingInclusion B y := rfl

#print axioms lie_mem_envelopingFiltration
#print axioms enveloping_degree_zero_commute
#print axioms enveloping_product_classes_commute
#print axioms orderedWords_linearIndependent
#print axioms orderedWords_span
#print axioms PBW.indexEquiv
#print axioms filteredPBW
#print axioms envelopingBasis
#print axioms UniversalEnvelopingAlgebra.ι_injective
#print axioms envelopingProductMap_bijective
#print axioms envelopingFactorization
