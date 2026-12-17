/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:49:32 +08:00
-/
module

public import CatLib.GroupTheory.MinimalNormalComponent
public import CatLib.GroupTheory.SolvableRadical
public import Mathlib.GroupTheory.Nilpotent

/-! # Lifting components of the quotient by the solvable radical

A nonsolvable finite group has a simple component modulo its radical.
The inverse image is subnormal. Distinct conjugates of the inverse
image meet only in the radical. These are the properties needed to
apply local obstructions to the section.
-/

public section
namespace CatLib

open Subgroup

variable {G L : Type*} [Group G] [Group L]

/-- The map from a preimage to the subgroup has the original kernel
up to the canonical subgroup equivalence. -/
theorem card_ker_subgroupComap (π : G →* L) (S : Subgroup L) :
    Nat.card (π.subgroupComap S).ker = Nat.card π.ker := by
  have eq : (π.subgroupComap S).ker = π.ker.subgroupOf (S.comap π) := by
    ext x
    change (π.subgroupComap S x = 1) ↔ π x.val = 1
    exact Subtype.ext_iff
  rw [eq]
  exact Nat.card_congr (subgroupOfEquivOfLe (S.ker_le_comap π)).toEquiv

/-- Pulling back a subgroup with disjoint distinct conjugates weakens
disjointness only by the kernel. -/
theorem conjugates_comap (π : G →* L) (S : Subgroup L)
    (conj : ∀ g : L, S.map (MulAut.conj g) = S ∨ Disjoint S (S.map (MulAut.conj g))) (y : G) :
    (S.comap π).map (MulAut.conj y) = S.comap π ∨
      ∀ x : S.comap π, (x : G) ∈ (S.comap π).map (MulAut.conj y) → π.subgroupComap S x = 1 := by
  rcases conj (π y) with eq | dis
  · left
    rw [map_equiv_eq_comap_symm] at eq ⊢
    ext x
    change π (y⁻¹ * x * y) ∈ S ↔ π x ∈ S
    rw [map_mul, map_mul, map_inv]
    exact SetLike.ext_iff.mp eq (π x)
  · right
    intro x hx
    apply Subtype.ext
    apply Subgroup.disjoint_def.mp dis (show π x.val ∈ S from x.property)
    obtain ⟨z, hz, e⟩ := hx
    refine ⟨π z, hz, ?_⟩
    change π y * π z * (π y)⁻¹ = π x.val
    rw [← e]
    change _ = π (y * z * y⁻¹)
    rw [map_mul, map_mul, map_inv]

/-- A nonabelian simple quotient of a subnormal subgroup with kernel
the solvable radical. Distinct conjugates meet only in the kernel. -/
theorem exists_radical_section [Finite G] (ns : ¬ Group.IsSolvable G) :
    ∃ (S : Subgroup (G ⧸ solvableRadical G)) (E : Subgroup G) (f : E →* S),
      IsSimpleGroup S ∧ ¬ IsMulCommutative S ∧ E.IsSubnormal ∧ Function.Surjective f ∧
      Nat.card f.ker = Nat.card (solvableRadical G) ∧
      ∀ y : G, E.map (MulAut.conj y) = E ∨
        ∀ x : E, (x : G) ∈ E.map (MulAut.conj y) → f x = 1 := by
  let R := solvableRadical G
  let π := QuotientGroup.mk' R
  have nt : Nontrivial (G ⧸ R) := by
    by_contra h
    let := not_nontrivial_iff_subsingleton.mp h
    exact ns (Group.isSolvable_of_subgroup_quotient R)
  rcases exists_subnormal_component_or_normal_pgroup (G ⧸ R) with
    ⟨S, simple, nonab, sub, conj⟩ | ⟨N, p, _, ne, prime, grp, _⟩
  · refine ⟨S, S.comap π, π.subgroupComap S, simple, nonab, sub.comap π,
      π.subgroupComap_surjective S (QuotientGroup.mk'_surjective R), ?_,
      conjugates_comap π S conj⟩
    rw [card_ker_subgroupComap, QuotientGroup.ker_mk']
  · let : Fact p.Prime := ⟨prime⟩
    let := grp.isNilpotent
    exact (ne (eq_bot_of_solvable_normal_quotient_radical N)).elim

end CatLib
