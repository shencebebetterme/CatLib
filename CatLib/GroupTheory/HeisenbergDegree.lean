/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:46:27 +08:00
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.ZMod.QuotientGroup

/-! # A permutation degree bound from the Heisenberg relations

If a central commutator a = [c,b] of prime order q moves a point,
one of the two commuting pairs (a,b) or (a,c) has an orbit of size q².
-/

public section
namespace CatLib.HeisenbergDegree

open Subgroup
open scoped commutatorElement

variable {S Ω : Type*} [Group S] [Finite S] [MulAction S Ω] [Finite Ω]
    {q : ℕ} [Fact q.Prime] {a b c : S} {x : Ω}

/-- A nonidentity element generates a cyclic group of prime order. -/
private theorem generator (ha : a^q = 1) {t : S} (ht : t ∈ zpowers a) (ne : t ≠ 1) :
    ∃ n : ℤ, t^n = a := by
  have nt : a ≠ 1 := by
    rintro rfl
    exact ne (by simpa using ht)
  have card : Nat.card (zpowers a) = q := (Nat.card_zpowers a).trans (orderOf_eq_prime ha nt)
  have e : zpowers t = zpowers a := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr ht)
    have pow := pow_card_eq_one' (x := (⟨t,ht⟩ : zpowers a))
    rw [card] at pow
    rw [card, Nat.card_zpowers, orderOf_eq_prime (congrArg (zpowers a).subtype pow) ne]
  apply mem_zpowers_iff.mp
  rw [e]
  exact mem_zpowers _

omit [Finite S] in
private theorem commute_powers (h : Commute a b) (s : zpowers a) (t : zpowers b) :
    Commute (s : S) (t : S) := by
  obtain ⟨i,hi⟩ := mem_zpowers_iff.mp s.property
  obtain ⟨j,hj⟩ := mem_zpowers_iff.mp t.property
  rw [← hi, ← hj]
  exact (h.zpow_left i).zpow_right j

/-- On fewer than q² points, any commuting q-element must send x
to the same orbit under a. -/
private theorem orbit (ha : a^q = 1) (hb : b^q = 1)
    (ab : Commute a b) (moved : a • x ≠ x) (small : Nat.card Ω < q^2) :
    ∃ s ∈ zpowers a, b • x = s • x := by
  by_contra! outside
  have na : a ≠ 1 := by rintro rfl; exact moved (one_smul S x)
  have nb : b ≠ 1 := fun e => outside 1 (one_mem _) (by rw [e])
  let f : zpowers a × zpowers b →* S := {
    toFun z := z.1.val * z.2.val
    map_one' := one_mul _
    map_mul' y z := by
      change (y.1.val * z.1.val) * (y.2.val * z.2.val) =
        y.1.val * y.2.val * (z.1.val * z.2.val)
      rw [mul_assoc, ← mul_assoc z.1.val, (commute_powers ab z.1 y.2).eq, mul_assoc, mul_assoc] }
  have free (z : zpowers a × zpowers b) (fix : f z • x = x) : z = 1 := by
    obtain ⟨s,t⟩ := z
    change (s.val * t.val) • x = x at fix
    have h := MulAction.mem_stabilizer_iff.mpr fix
    have et : t.val = 1 := by
      by_contra ne
      obtain ⟨n, hn⟩ := generator hb t.property ne
      have eq := MulAction.mem_stabilizer_iff.mp ((MulAction.stabilizer S x).zpow_mem h n)
      rw [(commute_powers ab s t).mul_zpow, hn, mul_smul] at eq
      apply outside (s.val^n)⁻¹ ((zpowers a).inv_mem ((zpowers a).zpow_mem s.property n))
      exact (eq_inv_smul_iff.mpr eq)
    rw [et, mul_one] at h
    have es : s.val = 1 := by
      by_contra ne
      obtain ⟨n,hn⟩ := generator ha s.property ne
      apply moved
      rw [← hn]
      exact MulAction.mem_stabilizer_iff.mp ((MulAction.stabilizer S x).zpow_mem h n)
    exact Prod.ext (Subtype.ext es) (Subtype.ext et)
  have inj : Function.Injective (fun z => f z • x) := by
    intro s t eq
    apply inv_mul_eq_one.mp
    apply free
    rw [map_mul, map_inv, mul_smul, ← show f s • x = f t • x from eq, inv_smul_smul]
  have le := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_prod, Nat.card_zpowers, Nat.card_zpowers,
    orderOf_eq_prime ha na, orderOf_eq_prime hb nb, ← sq] at le
  exact small.not_ge le

/-- A central commutator detected by an action of a group with
the Heisenberg relations forces at least q² points. -/
theorem card_ge (ha : a^q = 1) (hb : b^q = 1) (hc : c^q = 1)
    (ab : Commute a b) (ac : Commute a c) (cb : ⁅c,b⁆ = a)
    (moved : a • x ≠ x) : q^2 ≤ Nat.card Ω := by
  by_contra! small
  obtain ⟨s,hs,bs⟩ := orbit ha hb ab moved small
  obtain ⟨t,ht,ct⟩ := orbit ha hc ac moved small
  have ca := (commute_powers ac ⟨s,hs⟩ ⟨c,mem_zpowers c⟩).eq
  have ba := (commute_powers ab ⟨t,ht⟩ ⟨b,mem_zpowers b⟩).eq
  have st := (commute_powers (Commute.refl a) ⟨s,hs⟩ ⟨t,ht⟩).eq
  have eq : (c*b) • x = (b*c) • x := by
    rw [mul_smul, bs, ← mul_smul, ← show s*c = c*s from ca, mul_smul, ct, ← mul_smul,
      show s*t = t*s from st, mul_smul, ← bs, ← mul_smul, show t*b = b*t from ba,
      mul_smul, ← ct, ← mul_smul]
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc] at cb
  rw [cb, (ab.mul_right ac).eq, mul_smul] at eq
  exact moved (MulAction.injective (b*c) eq)

end CatLib.HeisenbergDegree
