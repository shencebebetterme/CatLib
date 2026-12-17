/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:38:33 +08:00
-/
module

public import CatLib.GroupTheory.PSL2Order
public import CatLib.GroupTheory.AffineDegree

/-! # The two prime tests from an affine subgroup

Suppose a Sylow p-subgroup T of the units of a finite field E acts on
translations by multiplication, and the p-part of the ambient group
order divides |Eˣ|. The cyclic dilation subgroup then contains a Sylow
p-subgroup of the ambient group. If translations act nontrivially on
the cosets of each solvable subgroup, the affine degree bound rules out
p-power index.
-/

public section
namespace CatLib.PSLPrime

open Subgroup
universe w

variable {E S : Type*} [Field E] [Group S] {p : ℕ}

/-- One nontrivial translation detects the full group of dilations. -/
theorem dilation_injective {T : Subgroup Eˣ} (f : T →* S) (U : E → S)
    (add : ∀ a b, U (a+b) = U a * U b)
    (scale : ∀ (t : T) a, f t * U a = U ((t : Eˣ) * a) * f t)
    {u : E} (nu : U u ≠ 1) : Function.Injective f := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro t ht
  by_contra nt
  have nz : ((t : Eˣ) : E) - 1 ≠ 0 :=
    sub_ne_zero.mpr fun e => nt (show t = 1 from Subtype.ext (Units.ext e))
  let a := u / (((t : Eˣ) : E) - 1)
  have step : (t : Eˣ) * a = u + a := by
    have e : (((t : Eˣ) : E) - 1) * a = u := mul_div_cancel₀ _ nz
    rw [sub_mul, one_mul] at e
    exact sub_eq_iff_eq_add.mp e
  have h := scale t a
  rw [MonoidHom.mem_ker.mp ht, one_mul, mul_one, step, add] at h
  exact nu (mul_right_cancel (h.symm.trans (one_mul _).symm))

/-- A Sylow subgroup of Eˣ embedded into S has index prime to p
when the p-part of |S| divides |Eˣ|. -/
theorem cyclic_index_of_injective [Finite E] [Finite S] [Fact p.Prime] {m : ℕ}
    (cop : ¬ p ∣ m) (bound : Nat.card S ∣ m * Nat.card Eˣ)
    (dvd : p ∣ Nat.card Eˣ) (T : Sylow p Eˣ) (f : T →* S) (inj : Function.Injective f) :
    p ∣ Nat.card S ∧ ¬ p ∣ f.range.index := by
  have hp : p.Prime := Fact.out
  have card : Nat.card f.range = Nat.card T :=
    (Nat.card_congr (MonoidHom.ofInjective inj).toEquiv).symm
  have tdiv : p ∣ Nat.card T := by
    rw [← T.1.index_mul_card] at dvd
    exact (hp.dvd_mul.mp dvd).resolve_left T.not_dvd_index
  have co : ¬ p ∣ f.range.index := by
    rw [← f.range.index_mul_card, card, ← T.1.index_mul_card, ← mul_assoc] at bound
    exact fun h => hp.not_dvd_mul cop T.not_dvd_index
      (h.trans (Nat.dvd_of_mul_dvd_mul_right Nat.card_pos bound))
  refine ⟨?_,co⟩
  rw [← f.range.index_mul_card, card]
  exact dvd_mul_of_dvd_right tdiv _

/-- An affine subgroup gives the multiplier and solvable-index tests
at the same prime. Neither simplicity nor an exact order is required. -/
theorem affine_prime [Finite E] [Finite S] [Fact p.Prime] {m : ℕ}
    (cop : ¬ p ∣ m) (bound : Nat.card S ∣ m * Nat.card Eˣ)
    (dvd : p ∣ Nat.card Eˣ) (T : Sylow p Eˣ) (f : T →* S) (U : E → S)
    (zero : U 0 = 1) (add : ∀ a b, U (a+b) = U a * U b)
    (scale : ∀ (t : T) a, f t * U a = U ((t : Eˣ) * a) * f t)
    {u : E} (nu : U u ≠ 1)
    (move : ∀ J : Subgroup S, Group.IsSolvable J → ∃ x : S ⧸ J, U u • x ≠ x) :
    p ∣ Nat.card S ∧ SatisfiesMp.{w} S p ∧ SatisfiesCp S p := by
  have hp : p.Prime := Fact.out
  have inj := dilation_injective f U add scale nu
  have card : Nat.card f.range = Nat.card T :=
    (Nat.card_congr (MonoidHom.ofInjective inj).toEquiv).symm
  obtain ⟨div,co⟩ := cyclic_index_of_injective cop bound dvd T f inj
  have : IsCyclic f.range := isCyclic_of_surjective _ f.rangeRestrict_surjective
  refine ⟨div, PSL2Prime.multiplier_of_cyclic_index f.range hp co, ?_⟩
  intro J sol n eq
  have d : p^n ∣ f.range.index * Nat.card T := by
    rw [← card, index_mul_card, ← eq]
    exact J.index_dvd_card
  have le := Nat.le_of_dvd Nat.card_pos
    (((hp.coprime_iff_not_dvd.mpr co).pow_left n).dvd_of_dvd_mul_left d)
  rw [← eq] at le
  let := MulAction.compHom (S ⧸ J) f
  apply le.not_gt
  apply AffineDegree.card_lt (T := T) (Ω := S ⧸ J) (fun a x => U a • x)
  · simp [zero]
  · simp [add, mul_smul]
  · intro t nt
    refine ⟨(t : Eˣ), fun e => nt (Subtype.ext (Units.ext e)), fun a x => ?_⟩
    change f t • U a • x = U ((t : Eˣ) * a) • f t • x
    rw [← mul_smul, scale, mul_smul]
  · obtain ⟨x,hx⟩ := move J sol
    exact ⟨x,u,hx⟩

end CatLib.PSLPrime
