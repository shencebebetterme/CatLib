/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:14:17 +08:00
-/
module

public import CatLib.GroupTheory.SolvableIndex
public import Mathlib.GroupTheory.Subgroup.Simple

/-! # The coset action for subgroups of coprime indices

When the indices of H and J are coprime, restricting the coset action
on G/J to H leaves it transitive. Every subnormal subgroup of H of
order coprime to the degree therefore acts trivially. We use relative
indices to check this for each conjugate of the stabilizer.
-/

public section
namespace CatLib

open Subgroup

variable {S : Type*} [Group S] [Finite S] {H J : Subgroup S}

/-- The index in H of its intersection with J is the full index of J
when the two indices are coprime. -/
theorem relIndex_eq_of_coprime_indices (cop : H.index.Coprime J.index) :
    J.relIndex H = J.index := by
  have dvd : J.index * H.index ∣ (J ⊓ H).index :=
    cop.symm.mul_dvd_of_dvd_of_dvd (index_dvd_of_le inf_le_left)
      (index_dvd_of_le inf_le_right)
  have eq := le_antisymm (index_inf_le (H := J) (K := H))
    (Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite) dvd)
  rw [index_inf] at eq
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero index_ne_zero_of_finite) eq

/-- A subnormal subgroup of H with order coprime to the degree of G/J
lies in the kernel of the coset action. -/
theorem le_core_of_coprime_indices (cop : H.index.Coprime J.index)
    {N : Subgroup H} (sub : N.IsSubnormal) (c : (Nat.card N).Coprime J.index) :
    N ≤ J.normalCore.subgroupOf H := by
  intro x hx g
  let L := J.comap (MulAut.conj g : S →* S)
  have eq : L.index = J.index := J.index_comap_of_surjective (MulAut.conj g).surjective
  have idx : (L.subgroupOf H).index = J.index :=
    (relIndex_eq_of_coprime_indices (H := H) (J := L) (by rwa [eq])).trans eq
  have le : N ≤ L.subgroupOf H := relIndex_eq_one.mp
    (Nat.eq_one_of_dvd_coprimes c (relIndex_dvd_card _ _)
      ((relIndex_dvd_index_of_subnormal _ sub).trans (dvd_of_eq idx)))
  exact le hx

/-- A nontrivial normal subgroup of H must share a prime divisor with
the index of any proper J of index coprime to that of H in a simple
group. This applies in particular to normal p-subgroups. -/
theorem not_coprime_normal_index [IsSimpleGroup S]
    (cop : H.index.Coprime J.index) (proper : J ≠ ⊤)
    {N : Subgroup H} [N.Normal] (ne : N ≠ ⊥) (c : (Nat.card N).Coprime J.index) :
    False := by
  have core : J.normalCore = ⊥ := (Normal.eq_bot_or_eq_top _).resolve_right fun e =>
    proper (top_unique (e.ge.trans J.normalCore_le))
  have le := le_core_of_coprime_indices cop (Normal.isSubnormal (inferInstance : N.Normal)) c
  rw [core] at le
  exact ne (N.eq_bot_iff_forall.mpr fun x hx => Subtype.ext (le hx))

end CatLib
