/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:15:03 +08:00
-/
module

public import CatLib.GroupTheory.AffineFixed
public import CatLib.GroupTheory.SL2SectionBound
import CatLib.GroupTheory.SolvableRadical

/-! # A unique common fixed point over an even field -/

public section
namespace CatLib.SymplecticPrime

open Matrix Subgroup PSL2Prime
open scoped MatrixGroups

variable {E S : Type*} [Field E] [Finite E] [Group S] [Finite S]

/-- Over an even field the center of SL₂ is trivial. -/
theorem center_trivial (even : Even (Nat.card E)) : center SL(2,E) = ⊥ := by
  have dvd : Nat.card (center SL(2,E)) ∣ Nat.card E - 1 := by
    rw [← Nat.card_units, Nat.card_congr (SpecialLinearGroup.center_equiv_rootsOfUnity
      (n := Fin 2) (R := E)).toEquiv]
    exact card_subgroup_dvd_card _
  have cop : ¬ 2 ∣ Nat.card (center SL(2,E)) := by
    obtain ⟨m,hm⟩ := even
    have : 1 < Nat.card E := Finite.one_lt_card
    exact fun h => by have := h.trans dvd; omega
  apply eq_bot_iff.mpr
  intro x hx
  exact CyclicSylow.eq_one_of_coprime cop hx (a := 1) (by
    rw [pow_one]; exact SL2Section.center_square hx)

/-- A nontrivial action on at most Q+1 points with degree prime to Q
has a unique point fixed by the translations of SL₂(Q). -/
theorem unique_fixed (f : SL(2,E) →* S) (cent : f.ker ≤ center SL(2,E))
    (hE : 4 ≤ Nat.card E) (even : Even (Nat.card E))
    (J : Subgroup S) (sol : Group.IsSolvable J)
    (size : J.index ≤ Nat.card E + 1) (cop : (Nat.card E).Coprime J.index) :
    ∃! x : S ⧸ J, ∀ a : E, f (SpecialLinearGroup.transvection zero_ne_one a) • x = x := by
  classical
  let Ω := S ⧸ J
  let π := QuotientGroup.mk' (center SL(2,E))
  let g : PSL(2,E) →* S := QuotientGroup.lift _ f (by rw [center_trivial even]; exact bot_le)
  let U (a : E) (x : Ω) := g (translation a) • x
  let t := g.comp (splitTorus E).subtype
  let := MulAction.compHom Ω t
  let P (x : Ω) := ∃ a : E, U a x ≠ x
  have low : Nat.card (splitTorus E) < Nat.card {x // P x} := by
    apply AffineDegree.card_moving (T := splitTorus E) U
    · simp [U,translation_zero]
    · simp [U,translation_add,mul_smul]
    · intro s ns
      obtain ⟨r,nr,e⟩ := split_scales s ns
      refine ⟨r,nr,fun a x => ?_⟩
      change g s • g (translation a) • x = g (translation (r*a)) • g s • x
      rw [← mul_smul, ← map_mul, e, map_mul, mul_smul]
    · have : Group.IsSolvable f.ker :=
        Group.isSolvable_of_isSolvable_injective (inclusion_injective cent)
      let K := J.comap f
      have : Group.IsSolvable K := solvable_comap f J
      have proper := proper_of_solvable hE (K.map π)
        (Group.isSolvable_of_surjective (π.subgroupMap_surjective K))
      obtain ⟨z,moved⟩ := moves_coset hE _ proper translation_one_ne
      obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective z
      obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (center SL(2,E)) y
      refine ⟨QuotientGroup.mk (f a),1,fun eq => moved ?_⟩
      let u : SL(2,E) := SpecialLinearGroup.transvection zero_ne_one 1
      have h : (f a)⁻¹ * (f u * f a) ∈ J := QuotientGroup.eq.mp eq.symm
      apply Eq.symm
      change QuotientGroup.mk (π a) = (QuotientGroup.mk (π u * π a) : PSL(2,E) ⧸ K.map π)
      rw [QuotientGroup.eq, ← map_inv, ← map_mul, ← map_mul]
      exact mem_map_of_mem π (show a⁻¹ * (u*a) ∈ K by
        rw [show K = J.comap f from rfl, mem_comap, map_mul, map_inv, map_mul]; exact h)
  have tor : Nat.card E - 1 ≤ Nat.card (splitTorus E) := by
    have two : (Nat.card E - 1).Coprime 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨m,hm⟩ := even; omega)).symm
    exact Nat.le_of_dvd Nat.card_pos (two.dvd_of_dvd_mul_left (SL2Section.split_card_dvd E))
  let := Fintype.ofFinite Ω
  have single : Subsingleton {x // ¬ P x} := by
    apply Fintype.card_le_one_iff_subsingleton.mp
    rw [Fintype.card_subtype_compl, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    change Nat.card Ω ≤ Nat.card E + 1 at size
    omega
  let := Fintype.ofFinite E
  obtain ⟨p,_,n,hp,card⟩ := FiniteField.card' E
  rw [← Nat.card_eq_fintype_card] at card
  have : Fact p.Prime := ⟨hp⟩
  have pg : IsPGroup p (Multiplicative E) := IsPGroup.of_card (n := n.val) card
  have nd : ¬ p ∣ Nat.card Ω := hp.coprime_iff_not_dvd.mp
    (cop.of_dvd_left (by rw [card]; exact dvd_pow_self _ n.ne_zero))
  let w : Multiplicative E →* S := {
    toFun a := g (translation a.toAdd)
    map_one' := by rw [show Multiplicative.toAdd 1 = (0:E) from rfl,translation_zero,map_one]
    map_mul' a b := by
      change g (translation (a.toAdd+b.toAdd)) = _
      rw [translation_add,map_mul] }
  let := MulAction.compHom Ω w
  obtain ⟨x,hx⟩ := pg.nonempty_fixed_point_of_prime_not_dvd_card Ω nd
  have fix (a : E) : U a x = x := MulAction.mem_fixedPoints.mp hx (Multiplicative.ofAdd a)
  refine ⟨x,fix,fun y hy => ?_⟩
  exact congrArg Subtype.val (single.allEq
    ⟨y,fun ⟨a,h⟩ => h (hy a)⟩ ⟨x,fun ⟨a,h⟩ => h (fix a)⟩)

end CatLib.SymplecticPrime
