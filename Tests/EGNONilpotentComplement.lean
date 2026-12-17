/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:12:43 +08:00
-/
import CatLib.GroupTheory.NilpotentComplement

open CatLib Subgroup

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

example (M F : Subgroup G) [M.Normal] [F.Normal] (le : F ≤ M)
    [Group.IsNilpotent F] (nn : ¬ Group.IsNilpotent M)
    {n : ℕ} (order : Nat.card M = p^n * Nat.card F) :
    ∃ K P : Subgroup G, K.Normal ∧ Group.IsNilpotent K ∧ (¬ p ∣ Nat.card K) ∧
      IsPGroup p P ∧ K ⊔ P = M ∧ ¬ P.Normal :=
  exists_normal_nilpotent_complement M F le nn order

example (K : Subgroup G) [K.Normal] (cop : ¬ p ∣ Nat.card K)
    {a : ℕ} (idx : K.index = p^a) (P : Sylow p G) :
    IsComplement' K P.1 :=
  complementary_sylow K cop idx P

#print axioms CatLib.nilpotent_of_normal_complements
#print axioms CatLib.exists_characteristic_p_complement
#print axioms CatLib.complementary_sylow
#print axioms CatLib.exists_normal_nilpotent_complement
