/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:14:51 +08:00
-/
module

public import CatLib.GroupTheory.CoprimeActionIndex
public import CatLib.GroupTheory.ElementaryNormal
public import CatLib.GroupTheory.SolvableIndex
public import Mathlib.GroupTheory.PGroup

/-! # Wielandt's three indices argument for simple groups

In a simple group it is enough that the first subgroup be solvable.
A minimal normal subgroup of it has prime power order, hence order
coprime to at least one of the other two indices. This is the simple
case of Wielandt's criterion in Robinson, *A Course in the Theory of
Groups*, exercise on three soluble subgroups. In Howlett–Isaacs §2
this replaces an appeal to Hall's criterion for solvability.
-/

public section
namespace CatLib

open Subgroup

variable {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]

/-- Three pairwise coprime indices force one of the last two subgroups
to be the whole simple group if the first one is solvable. -/
theorem wielandt_indices {H J L : Subgroup S} (sol : Group.IsSolvable H)
    (hj : H.index.Coprime J.index) (hl : H.index.Coprime L.index)
    (jl : J.index.Coprime L.index) : J = ⊤ ∨ L = ⊤ := by
  by_cases zero : H = ⊥
  · rw [zero, index_bot] at hj
    exact Or.inl (index_eq_one.mp (Nat.eq_one_of_dvd_coprimes hj J.index_dvd_card dvd_rfl))
  have : Nontrivial H := H.nontrivial_iff_ne_bot.mpr zero
  obtain ⟨N, p, normal, ne, _, _, hp, _, exp⟩ :=
    exists_minimal_normal_elementary (⊤ : Subgroup H) top_ne_bot
  have : Fact p.Prime := ⟨hp⟩
  have pn : IsPGroup p N := fun x => ⟨1, by simpa using exp x⟩
  obtain ⟨m, size⟩ := pn.exists_card_eq
  by_cases d : p ∣ J.index
  · have cop : Nat.Coprime (Nat.card N) L.index := by
      rw [size]
      exact (hp.coprime_iff_not_dvd.mpr
        (fun h => hp.ne_one (Nat.eq_one_of_dvd_coprimes jl d h))).pow_left m
    exact Or.inr (Classical.byContradiction fun bad => not_coprime_normal_index hl bad ne cop)
  · have cop : Nat.Coprime (Nat.card N) J.index := by
      rw [size]
      exact (hp.coprime_iff_not_dvd.mpr d).pow_left m
    exact Or.inl (Classical.byContradiction fun bad => not_coprime_normal_index hj bad ne cop)

/-- At most two primes can occur as bases of prime power indices of
solvable subgroups in a finite nonabelian simple group. -/
theorem satisfiesCp_of_three (nonab : ¬ IsMulCommutative S) {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    SatisfiesCp S p ∨ SatisfiesCp S q ∨ SatisfiesCp S r := by
  have proper (H : Subgroup S) (sol : Group.IsSolvable H) : H ≠ ⊤ := by
    rintro rfl
    exact nonab (isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr
      (Group.isSolvable_of_surjective (MonoidHom.range_eq_top.mp (range_subtype ⊤)))))
  by_contra fail
  unfold SatisfiesCp at fail
  push Not at fail
  obtain ⟨⟨H,hs,a,e⟩,⟨J,js,b,f⟩,⟨L,ls,c,g⟩⟩ := fail
  have hj : H.index.Coprime J.index := by rw [e,f]; exact Nat.coprime_pow_primes a b hp hq pq
  have hl : H.index.Coprime L.index := by rw [e,g]; exact Nat.coprime_pow_primes a c hp hr pr
  have jl : J.index.Coprime L.index := by rw [f,g]; exact Nat.coprime_pow_primes b c hq hr qr
  exact (wielandt_indices hs hj hl jl).elim (proper J js) (proper L ls)

end CatLib
