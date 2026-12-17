/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:21:40 +08:00
-/
module

public import CatLib.GroupTheory.PSL2Arithmetic
public import CatLib.GroupTheory.PSL2Split
public import CatLib.GroupTheory.PSL2Nonsplit
public import CatLib.RepresentationTheory.Projective.HowlettIsaacs

/-! # Howlett–Isaacs Theorem 2.1 for all simple groups PSL₂(q)

We use either the split or the nonsplit torus to obtain a prime, without
assuming the classification of subgroups of PSL₂. This is the simple
group input for a component of this type in EGNO 7.12.23.
-/

public section
namespace CatLib

open scoped MatrixGroups
open PSL2Prime

universe w

/-- A component is given only up to group isomorphism. Both local tests
and the divisibility of the group order are invariant under this choice. -/
theorem HasHowlettIsaacsPrime.of_mulEquiv {S T : Type*} [Group S] [Group T]
    (e : S ≃* T) (h : HasHowlettIsaacsPrime.{w} T) : HasHowlettIsaacsPrime.{w} S := by
  obtain ⟨p,hp,d,mp,cp⟩ := h
  refine ⟨p,hp,(Nat.card_congr e.toEquiv).symm ▸ d,?_,?_⟩
  · intro H _ _ q sur cent
    have test := mp H (e.toMonoidHom.comp q) (e.surjective.comp sur)
    rw [MonoidHom.ker_comp_of_injective q e.toMonoidHom e.injective] at test
    exact test cent
  · intro J sol n eq
    let f := e.symm.toMonoidHom
    apply cp (J.comap f) (Group.isSolvable_of_isSolvable_injective
      (f.subgroupComap_injective J e.symm.injective)) n
    exact (J.index_comap_of_surjective (f := f) e.symm.surjective).trans eq

/-- Theorem 2.1 for PSL₂ over any finite field of order at least four. -/
theorem HasHowlettIsaacsPrime.psl2 (F : Type*) [Field F] [Finite F] (hF : 4 ≤ Nat.card F) :
    HasHowlettIsaacsPrime.{w} PSL(2,F) := by
  suffices ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card PSL(2,F) ∧
      SatisfiesMp.{w} PSL(2,F) p ∧ SatisfiesCp PSL(2,F) p by
    obtain ⟨p,hp,d,mp,cp⟩ := this
    have : Fact p.Prime := ⟨hp⟩
    exact ⟨p,hp,d,mp.central,cp⟩
  rcases odd_prime_or_two_power (by omega : Nat.card F - 1 ≠ 0) with ⟨p,hp,odd,d⟩ | ⟨e,he⟩
  · exact ⟨p,hp,split_prime hF hp odd d⟩
  rcases order_of_two_power hF he with prime | sq
  · obtain ⟨p,hp,odd,d⟩ := odd_prime_above hF he
    exact ⟨p,hp,nonsplit_prime hF prime hp odd d⟩
  · exact ⟨5,by decide,nine sq⟩

end CatLib
