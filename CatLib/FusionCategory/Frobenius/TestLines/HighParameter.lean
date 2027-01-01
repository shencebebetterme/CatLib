/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:25:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TestLines.BadPrimes

/-! # A parameter avoiding simultaneous zeros off a prescribed finite set
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal.Line
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Polynomial
variable {k E J : Type} [Field k] [Field E] [Finite J]
    {H D : k[X]} {P : Ideal k[X]} {u : J → k[X]}

theorem mapped_zero {p q : k[X]} (f : k[X] →+* E) (m : p ∣ q) (h : f p = 0) :
    f q = 0 := by
  obtain ⟨a,rfl⟩ := m
  rw [map_mul,h,zero_mul]

/-- Requiring high degree controls the pole at infinity. The congruences
at the finitely many primes where intercepts coincide control the finite
places, including places of degree greater than one. -/
theorem avoiding [Finite k] (large : Nat.card J < Nat.card k) (nz : H ≠ 0)
    (u : J → k[X]) (b : ℕ) :
    ∃ P : k[X], H ∣ P ∧ b < P.natDegree ∧
      ∀ {E : Type} [Field E] (f : k[X] →+* E), f H ≠ 0 → ∀ i j,
        f (u i + P) = 0 → f (u j + P) = 0 → u i = u j := by
  obtain ⟨D,d,r⟩ := bad_difference u
  obtain ⟨a,t⟩ := avoid large H u d
  let m := a.natDegree + b + 1
  let v := a + D * X^m
  have h : (D * X^m).natDegree = D.natDegree + m := by
    rw [natDegree_mul d (pow_ne_zero _ X_ne_zero),natDegree_X_pow]
  have e : v.natDegree = D.natDegree + m :=
    (natDegree_add_eq_right_of_natDegree_lt (by rw [h]; unfold m; omega)).trans h
  have ne : v ≠ 0 := fun z => by rw [z,natDegree_zero] at e; unfold m at e; omega
  refine ⟨H*v,dvd_mul_right _ _,?_,?_⟩
  · rw [natDegree_mul nz ne,e]
    unfold m
    omega
  intro E _ f w i j hi hj
  by_contra differ
  have eq := congrArg₂ HSub.hSub hi hj
  rw [sub_self,← map_sub,add_sub_add_right_eq_sub] at eq
  have q := mapped_zero f (r i j differ) eq
  apply t (RingHom.ker f) ⟨RingHom.ker_isPrime _,RingHom.mem_ker.mpr q⟩
    (fun z => w (RingHom.mem_ker.mp z)) i
  apply RingHom.mem_ker.mpr
  simpa only [v,map_add,map_mul,q,zero_mul,add_zero] using hi

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal.Line
