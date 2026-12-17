/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:57:06 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.CommutatorCharacter
public import CatLib.RepresentationTheory.Projective.ComponentPowers

/-! # Detecting the radical inside a perfect component

For an abelian Hall subgroup `P` of `E`, an element of the radical of
the scalar commutator pairing on `P` has trivial commutator with its whole
centralizer in `E`. If the order of `P` is prime to the order of the outer
automorphism group and `E` is perfect, the same holds on the normalizer
of `E` in the ambient group.
-/

public section
namespace CatLib.ProjectiveRep

open Subgroup

set_option backward.isDefEq.respectTransparency false

variable {k G : Type*} [Field k] [Group G] {ψ : G → G → kˣ}
  (X : ProjectiveRep ψ) [Nontrivial X.V]

include X

/-- The centralizer character at `x` has order dividing both the order
of `x` and the index of the Hall subgroup if it is trivial on that
subgroup. -/
theorem commutatorScalar_of_hall_radical (E : Subgroup G)
    (P : Subgroup E) [IsMulCommutative P] (x : P)
    (cop : Nat.Coprime (Nat.card P) P.index)
    (rad : ∀ a : P, commutatorScalar ψ a.val x.val = 1)
    {a : E} (ha : Commute (a : G) (x.val : G)) :
    commutatorScalar ψ a x.val = 1 := by
  let C := centralizer ({x.val} : Set E)
  have le : P ≤ C := by
    intro t ht
    exact mem_centralizer_singleton_iff.mpr
      (congrArg Subtype.val (mul_comm' (⟨t, ht⟩ : P) x))
  have comm (t : C) : Commute (t.val : G) (x.val : G) :=
    congrArg Subtype.val (mem_centralizer_singleton_iff.mp t.property)
  let χ : C →* kˣ :=
    { toFun t := commutatorScalar ψ t.val x.val
      map_one' := X.commutatorScalar_one _
      map_mul' t s := X.commutatorScalar_mul (comm t) (comm s) }
  have hk : P.subgroupOf C ≤ χ.ker := fun t ht => rad ⟨t.val, ht⟩
  have dk : χ.ker.index ∣ P.index :=
    (index_dvd_of_le hk).trans (relIndex_dvd_index_of_le le)
  have d : orderOf (x.val : G) ∣ Nat.card P := by
    rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe]
    exact orderOf_dvd_natCard x
  apply X.commutatorScalar_eq_one_of_coprime ha (Nat.Coprime.of_dvd d dk cop)
  have hac : a ∈ C := mem_centralizer_singleton_iff.mpr (Subtype.ext ha.eq)
  exact χ.ker.pow_index_mem (⟨a, hac⟩ : C)

/-- Extend the centralizer calculation from the component to its
normalizer using the order of the outer automorphism group. -/
theorem commute_of_hall_radical (E : Subgroup G) [Group.IsPerfect E]
    (P : Subgroup E) [IsMulCommutative P] (x : P)
    (cop : Nat.Coprime (Nat.card P) P.index)
    (out : Nat.Coprime (Nat.card P) (MulAut.conj (G := E)).range.index)
    (rad : ∀ a : P, commutatorScalar ψ a.val x.val = 1)
    {y : G} (hy : y ∈ normalizer (E : Set G)) (comm : Commute y (x.val : G)) :
    Commute (X.ρ y) (X.ρ x.val) := by
  have d : orderOf (x.val : G) ∣ Nat.card P := by
    rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe]
    exact orderOf_dvd_natCard x
  apply X.commute_of_commutatorScalar_eq_one comm
  apply X.commutatorScalar_eq_one_of_coprime comm (out.of_dvd_left d)
  obtain ⟨a, z, e, hz⟩ := normalizer_power E hy
  have hax : Commute (a : G) (x.val : G) := by
    have hm := (comm.pow_left (MulAut.conj (G := E)).range.index).eq
    rw [e, mul_assoc, (hz _).symm.eq, ← mul_assoc, ← mul_assoc] at hm
    exact mul_right_cancel hm
  rw [e, X.commutatorScalar_mul hax (hz _).symm, X.commutatorScalar_perfect E hz, mul_one]
  exact X.commutatorScalar_of_hall_radical E P x cop rad hax

end CatLib.ProjectiveRep
