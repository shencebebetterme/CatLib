/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 07:44:25 +08:00
-/
module

public import CatLib.FusionCategory.Signature.Pointed.Primary
public import Mathlib.Data.Nat.Factors

/-! # Higher central charges on pointed classes -/

@[expose] public section
noncomputable section
namespace CatLib.Signature.Pointed
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency false


variable {x y : unitary} {m n p : ℕ}

/-- Products of the two primary involutions for distinct primes, in
additive notation. -/
def pairs : Set unitary :=
  {a | ∃ (p q : ℕ) (b c : unitary), p ≠ q ∧ Atom p b ∧ Atom q c ∧ a = b+c}

def paired : AddSubgroup unitary := AddSubgroup.closure pairs

theorem Atom.trivial_signature (a : Atom p x) : ∀ σ, fp σ x.val = 0 := by
  obtain ⟨_,⟨i,h⟩,_⟩ := a
  exact h.signature.mpr ⟨_,rfl⟩

theorem Atom.pair {q : ℕ} (a : Atom p x) (b : Atom q y) : x+y ∈ paired := by
  by_cases e : p = q
  · subst q
    rw [a.cancel b]
    exact paired.zero_mem
  exact AddSubgroup.subset_closure ⟨p,q,x,y,e,a,b,rfl⟩

theorem paired_ker : paired ≤ psi.ker := by
  rw [paired,AddSubgroup.closure_le]
  rintro z ⟨p,q,a,b,_,u,v,rfl⟩
  refine ker_iff.mpr ⟨by rw [phase_add,u.2.2,v.2.2]; norm_num,fun σ => ?_⟩
  change fp σ (a.val+b.val) = 0
  rw [map_add,u.trivial_signature,v.trivial_signature,add_zero]

theorem paired_pointed : paired ≤ (pointedSubgroup ℂ).comap unitary.subtype := by
  rw [paired,AddSubgroup.closure_le]
  rintro z ⟨p,q,a,b,_,⟨_,⟨i,h⟩,_⟩,⟨_,⟨j,g⟩,_⟩,rfl⟩
  exact presents_iff.mpr ⟨_,h.add g⟩

theorem primary_alternative (a : Presents x.val ((p^n)^2)) (hp : p.Prime)
    (c : phase x ^ 2 = 1) : x = 0 ∨ Atom p x := by
  rcases sq_eq_one_iff.mp c with e|e
  · exact Or.inl (a.primary hp e)
  · exact Or.inr ⟨hp,⟨n,a⟩,e⟩

theorem paired_or_single (a : Presents x.val (n^2)) (c : phase x ^ 2 = 1) :
    x ∈ paired ∨ ∃ p y, Atom p y ∧ x-y ∈ paired := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    have pos : n ≠ 0 := by
      intro e
      have t := a.pos
      simp [e] at t
    by_cases evenOnly : ∀ {p}, Nat.Prime p → p ∣ n → p = 2
    · rw [Nat.eq_prime_pow_of_unique_prime_dvd pos evenOnly] at a
      rcases primary_alternative a Nat.prime_two c with e|r
      · exact Or.inl (e.symm ▸ paired.zero_mem)
      exact Or.inr ⟨2,x,r,by rw [sub_self]; exact paired.zero_mem⟩
    push Not at evenOnly
    obtain ⟨p,hp,dv,ne⟩ := evenOnly
    let m := ordProj[p] n
    let k := ordCompl[p] n
    have nk : m*k = n := Nat.ordProj_mul_ordCompl_eq_self ..
    have gt : 1 < m := hp.one_lt.trans_le (Nat.le_of_dvd (pow_pos hp.pos _)
      (Nat.dvd_ordProj_of_dvd pos hp dv))
    have small : k < n := by
      have pk : 0 < k := Nat.pos_of_mul_pos_left (nk.symm ▸ Nat.pos_of_ne_zero pos : 0 < m*k)
      exact (lt_mul_of_one_lt_left pk gt).trans_eq nk
    have cop : Nat.Coprime m k := (Nat.coprime_ordCompl hp pos).pow_left _
    have pp : Presents x.val (m^2*k^2) := by rw [← mul_pow,nk]; exact a
    obtain ⟨y,z,u,v,rfl⟩ := pp.coprime ((cop.pow_left 2).pow_right 2)
    have odd : Odd m := (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left ne)).pow
    have yc := u.odd odd
    rw [phase_add,mul_pow,yc,one_mul] at c
    rcases primary_alternative u hp yc with rfl|b
    · rw [zero_add]; exact ih k small v c
    rcases ih k small v c with mem|⟨q,w,d,h⟩
    · exact Or.inr ⟨p,y,b,by rwa [add_sub_cancel_left]⟩
    left
    have eq : y+z = (y+w)+(z-w) := by abel
    rw [eq]
    exact paired.add_mem (b.pair d) h

/-- Ng–Rowell–Wang–Zhang, Proposition 6.11. -/
theorem kernel :
    psi.ker ⊓ (pointedSubgroup ℂ).comap unitary.subtype = paired := by
  refine le_antisymm ?_ (le_inf paired_ker paired_pointed)
  rintro x ⟨ker,pt⟩
  obtain ⟨i,h⟩ := presents_iff.mp (show x.val ∈ pointedSubgroup ℂ from pt)
  obtain ⟨s,t⟩ := ker_iff.mp ker
  obtain ⟨n,rfl⟩ := h.signature.mp t
  rcases paired_or_single h (by rw [s,one_pow]) with w|⟨p,y,a,m⟩
  · exact w
  have z : y ∈ psi.ker := by
    simpa using psi.ker.sub_mem ker (paired_ker m)
  have ne := (ker_iff.mp z).1
  rw [a.2.2] at ne
  norm_num at ne

/-- Injectivity on a single primary subgroup, with arbitrary exponents
for the two pointed representatives. -/
theorem primary_injective (hp : p.Prime) (a : Presents x.val (p^m))
    (b : Presents y.val (p^n)) (e : psi x = psi y) : x = y := by
  have h : Presents (x-y).val (p^(m+n)) := by
    rw [pow_add,sub_eq_add_neg]
    exact a.add b.neg
  have t : x-y ∈ psi.ker := by rw [AddMonoidHom.mem_ker,map_sub,e,sub_self]
  obtain ⟨c,s⟩ := ker_iff.mp t
  obtain ⟨d,w⟩ := h.signature.mp s
  have dv : d ∣ p^(m+n) := by rw [w,sq]; exact dvd_mul_right _ _
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp dv
  rw [w] at h
  exact sub_eq_zero.mp (h.primary hp c)

end CatLib.Signature.Pointed
