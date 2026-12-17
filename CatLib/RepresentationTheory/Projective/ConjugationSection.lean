/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:40:33 +08:00
-/
module

public import CatLib.GroupTheory.SimpleSection
public import CatLib.RepresentationTheory.Projective.ComponentPowers
public import Mathlib.GroupTheory.Abelianization.Defs

/-! # Solvability and the outer conjugation action

If a normal subgroup and its centralizer are both solvable,
every nonabelian composition factor comes from the outer action. We
construct a nonabelian simple section of that action on which solvable
subgroup indices still descend by divisibility.
-/

public section
namespace CatLib.ProjectiveRep

open Subgroup

universe v
variable {G : Type v} [Group G]

/-- Solvability lifts from inertia to the centralizer whenever the
derived subgroup of the latter lies in inertia. -/
theorem solvable_centralizer_of_inertia (N : Subgroup G) [N.Normal] [Group.IsSolvable N]
    (I : Subgroup (G ⧸ N)) [Group.IsSolvable I]
    (derived : commutator (centralizer (N : Set G)) ≤
      (I.comap (QuotientGroup.mk' N)).subgroupOf (centralizer (N : Set G))) :
    Group.IsSolvable (centralizer (N : Set G)) := by
  let π := QuotientGroup.mk' N
  let H := I.comap π
  have le : N ≤ H := by
    intro x hx
    change (x : G ⧸ N) ∈ I
    rw [(QuotientGroup.eq_one_iff _).mpr hx]
    exact I.one_mem
  let : Group.IsSolvable H := by
    apply Group.isSolvable_of_ker_le_range (inclusion le) (π.subgroupComap I)
    intro x hx
    have eq : (x.val : G ⧸ N) = 1 := congrArg Subtype.val
      (show π.subgroupComap I x = 1 from hx)
    exact ⟨⟨x.val, (QuotientGroup.eq_one_iff _).mp eq⟩, rfl⟩
  let C := centralizer (N : Set G)
  let D := H.subgroupOf C
  let : Group.IsSolvable D := Group.isSolvable_of_isSolvable_injective
    (C.subtype.subgroupComap_injective H C.subtype_injective)
  apply Group.isSolvable_of_ker_le_range D.subtype Abelianization.of
  rw [D.range_subtype, Abelianization.ker_of]
  exact derived

/-- A nonabelian simple section can be chosen inside the image of the
outer conjugation action. This gives both an order obstruction and a
representation as a quotient of a subgroup of the automorphism group. -/
theorem simple_section_of_conjugation [Finite G] (ns : ¬ Group.IsSolvable G)
    (N : Subgroup G) [N.Normal] [Group.IsSolvable N]
    [Group.IsSolvable (centralizer (N : Set G))] :
    ∃ (S : Type v) (_ : Group S) (_ : Finite S), IsSimpleGroup S ∧
      ¬ IsMulCommutative S ∧ IsGroupSection S (G ⧸ N) ∧ IsGroupSection S (MulAut N) ∧
      Nat.card S ∣ (MulAut.conj (G := N)).range.index ∧
      ∀ I : Subgroup (G ⧸ N), Group.IsSolvable I → ∃ J : Subgroup S,
        Group.IsSolvable J ∧ 1 < J.index ∧ J.index ∣ I.index := by
  let C := centralizer (N : Set G)
  let A : G →* MulAut N := MulAut.conjNormal
  let D := (MulAut.conj (G := N)).range
  let : D.Normal := inner_normal N
  let : Group.IsSolvable D := Group.isSolvable_of_surjective
    (MulAut.conj (G := N)).rangeRestrict_surjective
  let π := (QuotientGroup.mk' D).comp A
  have ker (x : G) : x ∈ π.ker ↔ A x ∈ D := QuotientGroup.eq_one_iff (A x)
  have cent (x : G) : x ∈ C ↔ A x = 1 := by
    rw [mem_centralizer_iff]
    constructor
    · intro hx
      ext y
      change x * (y : G) * x⁻¹ = y
      rw [← hx _ y.property, mul_inv_cancel_right]
    · intro hx y hy
      have eq : x * y * x⁻¹ = y := congrArg (fun f : MulAut N => (f ⟨y,hy⟩ : G)) hx
      exact (mul_inv_eq_iff_eq_mul.mp eq).symm
  have le : C ≤ π.ker := fun x hx => (ker x).mpr ((cent x).mp hx ▸ D.one_mem)
  let g : π.ker →* D :=
    (A.comp π.ker.subtype).codRestrict D (fun x => (ker _).mp x.property)
  let : Group.IsSolvable π.ker := by
    apply Group.isSolvable_of_ker_le_range (inclusion le) g
    intro x hx
    exact ⟨⟨x.val, (cent _).mpr (congrArg Subtype.val (show g x = 1 from hx))⟩, rfl⟩
  have nπ : ¬ Group.IsSolvable π.range := by
    intro sol
    apply ns
    apply Group.isSolvable_of_ker_le_range π.ker.subtype π.rangeRestrict
    rw [MonoidHom.ker_rangeRestrict, range_subtype]
  have fact : N ≤ π.rangeRestrict.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    intro x hx
    exact (ker x).mpr ⟨⟨x, hx⟩, MulAut.conjNormal_val.symm⟩
  let q := QuotientGroup.lift N π.rangeRestrict fact
  have sur : Function.Surjective q :=
    QuotientGroup.lift_surjective_of_surjective N π.rangeRestrict π.rangeRestrict_surjective fact
  obtain ⟨S, _, _, simple, nonab, sec, step⟩ := exists_nonsolvable_simple_section nπ
  refine ⟨S, _, inferInstance, simple, nonab, sec.of_quotient sur,
    (sec.of_subgroup π.range.subtype_injective).of_quotient (QuotientGroup.mk'_surjective D),
    sec.card_dvd.trans π.range.card_subgroup_dvd_card, ?_⟩
  intro I sol
  obtain ⟨J, sj, pos, dvd⟩ := step (I.map q)
    (Group.isSolvable_of_surjective (q.subgroupMap_surjective I))
  exact ⟨J, sj, pos, dvd.trans (I.index_map_dvd sur)⟩

end CatLib.ProjectiveRep
