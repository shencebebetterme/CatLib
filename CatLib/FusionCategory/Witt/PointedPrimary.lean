/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:21:55 +08:00
-/
module

public import CatLib.FusionCategory.Signature.Pointed.Splitting
public import Mathlib.Algebra.DirectSum.Module

/-! # Primary decomposition of the pointed Witt subgroup

The prime here divides the dimension of a pointed representative. It need
not divide the additive order of its Witt class. Independence follows from
coprime dimensions of representatives, using uniqueness after condensation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open Signature.Pointed
open scoped DirectSum

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

/-- The classes represented by pointed categories of dimension a power of `p`. -/
def pointedPrimary (p : Nat.Primes) : AddSubgroup (WittGroup k) where
  carrier := {x | ∃ i : ℕ, Presents x (p.val ^ i)}
  zero_mem' := ⟨0, by rw [pow_zero]; exact presents_zero⟩
  add_mem' := by
    rintro x y ⟨m,a⟩ ⟨n,b⟩
    exact ⟨m+n, by rw [pow_add]; exact a.add b⟩
  neg_mem' := by
    rintro x ⟨m,a⟩
    exact ⟨m,a.neg⟩

/-- The subgroup represented in square prime-power dimension. -/
def pointedSquare (p : Nat.Primes) : AddSubgroup (WittGroup k) where
  carrier := {x | ∃ i : ℕ, Presents x ((p.val ^ i)^2)}
  zero_mem' := ⟨0, by rw [pow_zero,one_pow]; exact presents_zero⟩
  add_mem' := by
    rintro x y ⟨m,a⟩ ⟨n,b⟩
    exact ⟨m+n, by rw [pow_add,mul_pow]; exact a.add b⟩
  neg_mem' := by
    rintro x ⟨m,a⟩
    exact ⟨m,a.neg⟩

theorem pointedSquare_le (p : Nat.Primes) : pointedSquare k p ≤ pointedPrimary k p := by
  rintro x ⟨n,a⟩
  exact ⟨n*2, by rwa [pow_mul]⟩

/-- The two cosets are represented by even and odd exponents of the prime
in the dimension. Any pointed line of dimension `p` lifts the odd coset. -/
theorem pointedPrimary_eq {p : Nat.Primes} {a : WittGroup k} (h : Presents a p.val) :
    pointedPrimary k p = pointedSquare k p ⊔ AddSubgroup.zmultiples a := by
  refine le_antisymm ?_ (sup_le (pointedSquare_le k p)
    (AddSubgroup.zmultiples_le.mpr ⟨1,by rw [pow_one]; exact h⟩))
  rintro x ⟨n,t⟩
  rcases Nat.even_or_odd n with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · exact le_sup_left (a := pointedSquare k p) ⟨j,by rwa [← pow_mul,mul_two]⟩
  have m : x-a ∈ pointedSquare k p := by
    refine ⟨j+1,?_⟩
    rw [← pow_mul,show (j+1)*2 = 2*j+1+1 by omega,pow_succ,sub_eq_add_neg]
    exact t.add h.neg
  exact AddSubgroup.mem_sup.mpr ⟨_,m,_,AddSubgroup.mem_zmultiples a,sub_add_cancel _ _⟩

/-- The classes with a pointed representative of dimension prime to `p`. -/
def pointedPrimeTo (p : Nat.Primes) : AddSubgroup (WittGroup k) where
  carrier := {x | ∃ n, Presents x n ∧ p.val.Coprime n}
  zero_mem' := ⟨1,presents_zero,Nat.coprime_one_right _⟩
  add_mem' := by
    rintro x y ⟨m,a,h⟩ ⟨n,b,g⟩
    exact ⟨m*n,a.add b,h.mul_right g⟩
  neg_mem' := by
    rintro x ⟨m,a,h⟩
    exact ⟨m,a.neg,h⟩

theorem pointedPrimary_le (p : Nat.Primes) : pointedPrimary k p ≤ pointedSubgroup k := by
  rintro x ⟨_,h⟩
  exact presents_iff.mpr ⟨_,h⟩

theorem pointedPrimeTo_le (p : Nat.Primes) : pointedPrimeTo k p ≤ pointedSubgroup k := by
  rintro x ⟨_,h,_⟩
  exact presents_iff.mpr ⟨_,h⟩

theorem pointedPrimary_disjoint (p : Nat.Primes) :
    Disjoint (pointedPrimary k p) (pointedPrimeTo k p) := by
  rw [AddSubgroup.disjoint_def]
  rintro x ⟨i,a⟩ ⟨n,b,c⟩
  exact a.eq_zero_of_coprime b (c.pow_left i)

theorem pointedPrimary_sup (p : Nat.Primes) :
    pointedPrimary k p ⊔ pointedPrimeTo k p = pointedSubgroup k := by
  refine le_antisymm (sup_le (pointedPrimary_le k p) (pointedPrimeTo_le k p)) ?_
  intro x hx
  obtain ⟨n,h⟩ := presents_iff.mp hx
  have cop := Nat.coprime_ordCompl p.property h.pos.ne'
  rw [← Nat.ordProj_mul_ordCompl_eq_self n p.val] at h
  obtain ⟨y,z,a,b,e⟩ := h.split (cop.pow_left _)
  exact AddSubgroup.mem_sup.mpr ⟨y,⟨_,a⟩,z,⟨_,b,cop⟩,e.symm⟩

theorem pointedPrimary_le_primeTo {p q : Nat.Primes} (ne : q ≠ p) :
    pointedPrimary k q ≤ pointedPrimeTo k p := by
  rintro x ⟨i,a⟩
  exact ⟨_,a,((Nat.coprime_primes p.property q.property).mpr
    (fun e => ne (Subtype.ext e.symm))).pow_right i⟩

theorem pointedPrimary_independent : iSupIndep (pointedPrimary k) := by
  intro p
  exact (pointedPrimary_disjoint k p).mono_right
    (iSup_le fun _ => iSup_le fun ne => pointedPrimary_le_primeTo k ne)

theorem iSup_pointedPrimary : ⨆ p, pointedPrimary k p = pointedSubgroup k := by
  refine le_antisymm (iSup_le (pointedPrimary_le k)) ?_
  intro x hx
  obtain ⟨_,h⟩ := presents_iff.mp hx
  exact h.induction_on_primes fun p _ i _ a =>
    (le_iSup (pointedPrimary k) p) (show _ ∈ pointedPrimary k p from ⟨i,a⟩)

/-- Removing one primary factor leaves precisely the classes represented
in dimension prime to that prime. -/
theorem iSup_primeTo (p : Nat.Primes) :
    ⨆ q : {q // q ≠ p}, pointedPrimary k q.val = pointedPrimeTo k p := by
  let S := ⨆ q : {q // q ≠ p}, pointedPrimary k q.val
  have le : S ≤ pointedPrimeTo k p :=
    iSup_le fun q => pointedPrimary_le_primeTo k q.property
  refine le_antisymm le ?_
  have cover : pointedSubgroup k ≤ pointedPrimary k p ⊔ S := by
    rw [← iSup_pointedPrimary]
    refine iSup_le fun q => ?_
    by_cases e : q = p
    · subst q; exact le_sup_left
    exact (le_iSup (fun q : {q // q ≠ p} => pointedPrimary k q.val) ⟨q,e⟩).trans le_sup_right
  intro x hx
  obtain ⟨y,a,z,b,rfl⟩ := AddSubgroup.mem_sup.mp (cover (pointedPrimeTo_le k p hx))
  have t := (pointedPrimeTo k p).sub_mem hx (le b)
  rw [add_sub_cancel_right] at t
  rw [AddSubgroup.disjoint_def.mp (pointedPrimary_disjoint k p) a t,zero_add]
  exact b

section Sum
variable {A ι : Type*} [AddCommGroup A] [DecidableEq ι]
    {P : ι → AddSubgroup A} {T : AddSubgroup A}

theorem sum_range_of_iSup (e : iSup P = T) :
    (DirectSum.coeAddMonoidHom P).range = T := by
  subst T
  apply le_antisymm
  · rintro _ ⟨s,rfl⟩
    induction s using DirectSum.induction_on with
    | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
    | of p a => rw [DirectSum.coeAddMonoidHom_of]; exact le_iSup P p a.property
    | add x y hx hy => rw [map_add]; exact AddSubgroup.add_mem _ hx hy
  refine iSup_le fun p x hx => ⟨DirectSum.of _ p ⟨x,hx⟩,?_⟩
  exact DirectSum.coeAddMonoidHom_of P p ⟨x,hx⟩

/-- Addition identifies an independent direct sum with its generated subgroup. -/
def sumEquiv (h : iSupIndep P) (e : iSup P = T) :
    (⨁ i, ↥(P i)) ≃+ T :=
  (AddMonoidHom.ofInjective (f := DirectSum.coeAddMonoidHom P)
    h.dfinsuppSumAddHom_injective).trans (AddEquiv.addSubgroupCongr (sum_range_of_iSup e))

end Sum

/-- The addition map realizes the pointed Witt group as the direct sum of
its prime-power factors. -/
def pointedDecomposition :
    (⨁ p, ↥(pointedPrimary k p)) ≃+ pointedSubgroup k :=
  sumEquiv (pointedPrimary_independent k) (iSup_pointedPrimary k)

@[simp] theorem pointedDecomposition_of (p : Nat.Primes) (x : pointedPrimary k p) :
    (pointedDecomposition k (DirectSum.of _ p x)).val = x.val :=
  DirectSum.coeAddMonoidHom_of (pointedPrimary k) p x

/-- Coordinates restricted to all primes except `p`. -/
def pointedPrimeToDecomposition (p : Nat.Primes) :
    (⨁ q : {q // q ≠ p}, ↥(pointedPrimary k q.val)) ≃+ pointedPrimeTo k p :=
  sumEquiv ((pointedPrimary_independent k).comp Subtype.val_injective) (iSup_primeTo k p)

end CatLib.Witt
