/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:00:41 +08:00
-/
import CatLib.GroupTheory.CyclicCentralSection

open CatLib Subgroup
open scoped commutatorElement

example {E : Type*} [Group E] [Finite E]
    {A P H : Subgroup E} {p r : ℕ} [Fact p.Prime]
    (ap : A < P) (ph : P ≤ H) (na : H ≤ normalizer (A : Set E))
    (np : H ≤ normalizer (P : Set E)) (pp : A.relIndex P = p ^ r)
    {x y : E} (hx : x ∈ H) (hy : y ∈ H) (comm : ⁅x, y⁆ ∈ A) :
    ∃ Z : Subgroup E, A < Z ∧ Z ≤ P ∧ ⁅P, Z⁆ ≤ A ∧
      x ∈ normalizer (Z : Set E) ∧ y ∈ normalizer (Z : Set E) ∧
      ∃ m n : ℕ, Odd m ∧ ((∀ t ∈ Z, ⁅x ^ m * y ^ n, t⁆ ∈ A) ∨
        (∀ t ∈ Z, ⁅y ^ m * x ^ n, t⁆ ∈ A)) :=
  exists_cyclic_central_section ap ph na np pp hx hy comm

#print axioms CatLib.exists_odd_power_product_mem
#print axioms CatLib.exists_cyclic_central_subgroup
#print axioms CatLib.exists_cyclic_central_section
