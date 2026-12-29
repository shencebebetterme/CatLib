/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 07:51:14 +08:00
-/
module

public import CatLib.FusionCategory.Signature.Pointed.Planes
public import CatLib.FusionCategory.Signature.PointedIsing

/-! # The prime generators of the pointed higher charge kernel -/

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


variable {x : unitary} {m n : ℕ}

/-- Coprime orders of pointed representatives force a pseudounitary class to vanish. -/
theorem Presents.disjoint (a : Presents x.val m) (b : Presents x.val n)
    (cop : m.Coprime n) : x = 0 :=
  Subtype.ext (a.eq_zero_of_coprime b cop)

def primary (p : Nat.Primes) : unitary := (plane p p.property).choose

theorem primary_spec (p : Nat.Primes) :
    Presents (primary p).val (p.val^2) ∧ phase (primary p) = -1 :=
  (plane p p.property).choose_spec

theorem atom (p : Nat.Primes) : Atom p (primary p) :=
  ⟨p.property,⟨1,by rw [pow_one]; exact (primary_spec p).1⟩,(primary_spec p).2⟩

theorem primary_inj : Function.Injective primary := by
  intro p q e
  by_contra ne
  have cop := (Nat.coprime_primes p.property q.property).mpr (show p.val ≠ q.val from
    fun t => ne (Subtype.ext t))
  have t := (primary_spec q).1
  rw [← e] at t
  have ez := (primary_spec p).1.disjoint t ((cop.pow_left 2).pow_right 2)
  have o := (atom p).order
  rw [ez,addOrderOf_zero] at o
  contradiction

theorem primary_characterization (p : Nat.Primes) (h : Presents x.val (p.val^n)) :
    x = primary p ↔ addOrderOf x = 2 ∧ ∀ σ, fp σ x.val = 0 := by
  constructor
  · rintro rfl
    exact ⟨(atom p).order,(atom p).trivial_signature⟩
  rintro ⟨o,s⟩
  obtain ⟨d,e⟩ := h.signature.mp s
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow p.property).mp
    (show d ∣ p.val^n by rw [e,sq]; exact dvd_mul_right _ _)
  rw [e] at h
  have c : phase x ^ 2 = 1 := by
    have a := addOrderOf_nsmul_eq_zero x
    rw [o,two_smul] at a
    rw [sq,← phase_add,a,phase,map_zero]
    rfl
  rcases primary_alternative h p.property c with rfl|a
  · rw [addOrderOf_zero] at o; contradiction
  exact a.unique (atom p)

open Fermionic
local notation "J" => classOf Ising.model

theorem primary_two : (primary ⟨2,Nat.prime_two⟩).val = 8 • (J) := by
  have a : Atom 2 (4 • isingSquare) := by
    refine ⟨Nat.prime_two,⟨4,square_presents.nsmul 4⟩,?_⟩
    rw [show 4 • isingSquare = (isingSquare + isingSquare) +
      (isingSquare + isingSquare) by abel,phase_add,phase_add,phase_isingSquare,
      ← pow_add,← pow_add]
    exact Ising.ζ_pow_eight
  exact (congrArg Subtype.val ((atom ⟨2,Nat.prime_two⟩).unique a)).trans
    (mul_smul 4 2 _).symm

theorem primary_kernel :
    psi.ker ⊓ (pointedSubgroup ℂ).comap unitary.subtype =
      AddSubgroup.closure {z | ∃ p q : Nat.Primes, p ≠ q ∧ z = primary p + primary q} := by
  rw [kernel,paired]
  congr 1
  ext a
  constructor
  · rintro ⟨p,q,x,y,ne,h,k,rfl⟩
    exact ⟨⟨p,h.1⟩,⟨q,k.1⟩,fun e => ne (congrArg Subtype.val e),
      congrArg₂ (· + ·) (h.unique (atom ⟨p,h.1⟩)) (k.unique (atom ⟨q,k.1⟩))⟩
  rintro ⟨p,q,ne,rfl⟩
  exact ⟨_,_,_,_,fun e => ne (Subtype.ext e),atom p,atom q,rfl⟩

theorem infinite_kernel :
    Infinite ↥(psi.ker ⊓ (pointedSubgroup ℂ).comap unitary.subtype : AddSubgroup unitary) := by
  rw [kernel]
  let a : Nat.Primes := ⟨2,Nat.prime_two⟩
  let f (p : Nat.Primes) : paired := ⟨primary p + primary a,(atom p).pair (atom a)⟩
  exact Infinite.of_injective f (fun _ _ e =>
    primary_inj (add_right_cancel (congrArg Subtype.val e)))

end CatLib.Signature.Pointed
