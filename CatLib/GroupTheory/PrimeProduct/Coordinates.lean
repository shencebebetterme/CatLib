/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:43:07 +08:00
-/
module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Algebra.Field.ZMod

/-! # Affine coordinates for nonabelian groups of order pq -/

@[expose] public section
noncomputable section
namespace CatLib.PrimeProduct
open scoped Classical IsMulCommutative
set_option backward.isDefEq.respectTransparency false
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {G : Type} [Group G] [Finite G]

structure Frame (p q : ℕ) (G : Type) [Group G] where
  R : Subgroup G
  K : Subgroup G
  nr : R.Normal
  cr : Nat.card R = q
  ck : Nat.card K = p
  prod : R.IsComplement' K
  nonab : ¬ IsMulCommutative G

attribute [instance] Frame.nr

theorem exists_frame (lt : p < q) (card : Nat.card G = p*q) (nonab : ¬ IsMulCommutative G) :
    Nonempty (Frame p q G) := by
  have sub (l : ℕ) [Fact l.Prime] (h : l ∣ Nat.card G) : ∃ U : Subgroup G, Nat.card U = l := by
    simpa using Sylow.exists_subgroup_card_pow_prime (G := G) l (n := 1) (by simpa)
  obtain ⟨R,r⟩ := sub q (by rw [card]; exact dvd_mul_left _ _)
  obtain ⟨K,k⟩ := sub p (by rw [card]; exact dvd_mul_right _ _)
  refine ⟨⟨R,K,?_,r,k,Subgroup.isComplement'_of_coprime ?_ ?_,nonab⟩⟩
  · apply Subgroup.normal_of_index_eq_minFac_card
    have e := R.index_mul_card
    rw [r,card] at e
    rw [Nat.eq_of_mul_eq_mul_right hq.out.pos e,card]
    apply Nat.le_antisymm _ (Nat.minFac_le_of_dvd hp.out.two_le (dvd_mul_right p q))
    apply (Nat.le_minFac.mpr ?_).resolve_left
    · exact fun h => hp.out.ne_one (Nat.eq_one_of_mul_eq_one_right h)
    intro d hd dv
    rcases hd.dvd_mul.mp dv with h|h
    · exact ((Nat.prime_dvd_prime_iff_eq hd hp.out).mp h).symm.le
    rw [(Nat.prime_dvd_prime_iff_eq hd hq.out).mp h]
    exact lt.le
  · rw [r,k,card,mul_comm]
  rw [r,k]
  exact (Nat.coprime_primes hq.out hp.out).mpr lt.ne'

namespace Frame
variable (D : Frame p q G)
include D in
omit hp hq [Finite G] in
theorem total : Nat.card G = q*p := (Subgroup.IsComplement.card_mul_card D.prod).symm.trans (congrArg₂ (· * ·) D.cr D.ck)

instance cyclicR : IsCyclic D.R := isCyclic_of_prime_card D.cr
instance cyclicK : IsCyclic D.K := isCyclic_of_prime_card D.ck

def label : Multiplicative (ZMod q) ≃* D.R :=
  mulEquivOfCyclicCardEq (by rw [D.cr]; simp)

def r (i : ZMod q) : G := D.label (Multiplicative.ofAdd i)

omit hp [Finite G] in
theorem inj : Function.Injective D.r :=
  Subtype.val_injective.comp (D.label.injective.comp Multiplicative.ofAdd.injective)

omit hp [Finite G] in
@[simp] theorem zero : D.r 0 = 1 := congrArg Subtype.val D.label.map_one

omit hp [Finite G] in
theorem add (i j : ZMod q) : D.r (i+j) = D.r i * D.r j :=
  congrArg Subtype.val (D.label.map_mul (Multiplicative.ofAdd i) (Multiplicative.ofAdd j))

omit hp [Finite G] in
theorem pow (i : ZMod q) (m : ℕ) : D.r i ^ m = D.r (i*m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ,ih,Nat.cast_succ,mul_add,mul_one,D.add]

omit hp [Finite G] in
theorem mem (i : ZMod q) : D.r i ∈ D.R := (D.label _).property

omit hp [Finite G] in
theorem casesR {x : G} (hx : x ∈ D.R) : ∃ i, x = D.r i :=
  ⟨(D.label.symm ⟨x,hx⟩).toAdd,congrArg Subtype.val (D.label.apply_symm_apply ⟨x,hx⟩).symm⟩

omit hp [Finite G] in
theorem generates : Subgroup.zpowers (D.r 1) = D.R := by
  refine le_antisymm (Subgroup.zpowers_le.mpr (D.mem _)) ?_
  intro x hx
  obtain ⟨i,rfl⟩ := D.casesR hx
  simpa [D.pow] using (Subgroup.zpowers (D.r 1)).pow_mem (Subgroup.mem_zpowers _) i.val

def coord : ZMod q × D.K ≃ G :=
  (Equiv.prodCongr (Multiplicative.ofAdd.trans D.label.toEquiv) (Equiv.refl _)).trans
    (Equiv.ofBijective _ D.prod)

def shift (x : G) : ZMod q := (D.coord.symm x).1
def tail (x : G) : D.K := (D.coord.symm x).2

omit hp [Finite G] in
theorem write (x : G) : D.r (D.shift x) * D.tail x = x := D.coord.apply_symm_apply x

omit hp [Finite G] in
theorem read (i : ZMod q) (x : D.K) :
    D.shift (D.r i * x) = i ∧ D.tail (D.r i * x) = x := by
  have e := D.coord.symm_apply_apply (i,x)
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

end Frame
end CatLib.PrimeProduct