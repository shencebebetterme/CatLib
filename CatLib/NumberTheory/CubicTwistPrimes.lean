/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:02:02 +08:00
-/
module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.Data.Nat.GCD.BigOperators

/-! # Prime representatives for averaging the six even indicators

Every invertible residue modulo a common twist order, up to sign, has a
prime representative equal to two modulo three. A single cyclotomic field
of degree coprime to three therefore contains every indicator used for
these representatives. -/
@[expose] public section
namespace CatLib

/-- The sign of a unit can be chosen so its prime representative is
two modulo three, with the size of the prime arbitrarily large. -/
theorem prime_representative_mod_three {N : ℕ} [NeZero N] (dvd : 3 ∣ N)
    (u : (ZMod N)ˣ) (B : ℕ) :
    ∃ p > B,p.Prime ∧ p % 3=2 ∧ ((p:ZMod N)=u ∨ (p:ZMod N)= -u) := by
  let φ := ZMod.castHom dvd (ZMod 3)
  have nz : φ u≠0 := (u.isUnit.map φ).ne_zero
  have sign (x : ZMod 3) (h : x≠0) : x=2 ∨ -x=2 := by
    revert x
    decide
  have lift (x : ZMod N) (unit : IsUnit x) (two : φ x=2) :
      ∃ p>B,p.Prime ∧ p%3=2 ∧ (p:ZMod N)=x := by
    obtain ⟨p,hp,prime,e⟩ := Nat.forall_exists_prime_gt_and_eq_mod unit B
    have h : (p:ZMod 3)=2 := by rw [←two,←e,map_natCast]
    exact ⟨p,hp,prime,(ZMod.natCast_eq_natCast_iff' p 2 3).mp h,e⟩
  rcases sign (φ u) nz with pos | neg
  · obtain ⟨p,h,prime,mod,e⟩ := lift u u.isUnit pos
    exact ⟨p,h,prime,mod,.inl e⟩
  · obtain ⟨p,h,prime,mod,e⟩ := lift (-u) u.isUnit.neg (by rwa [map_neg])
    exact ⟨p,h,prime,mod,.inr e⟩

/-- The Euler totient of 120 times a product of distinct large primes
equal to two modulo three is coprime to three. -/
theorem coprime_three_totient_prime_product (S : Finset ℕ)
    (primes : ∀ p∈S,120<p ∧ p.Prime ∧ p%3=2) :
    Nat.Coprime 3 (120*∏ p∈S,p).totient := by
  induction S using Finset.induction_on with
  | empty => decide
  | @insert p S new ih =>
    obtain ⟨large,prime,two⟩ := primes p (Finset.mem_insert_self ..)
    have rest := fun q (hq : q∈S) => primes q (Finset.mem_insert_of_mem hq)
    have cop : p.Coprime (120*∏ q∈S,q) := by
      apply Nat.Coprime.mul_right
      · exact prime.coprime_iff_not_dvd.mpr (fun d => (Nat.le_of_dvd (by decide) d).not_gt large)
      · apply Nat.coprime_prod_right_iff.mpr
        intro q hq
        exact (Nat.coprime_primes prime (rest q hq).2.1).mpr (fun eq => new (eq ▸ hq))
    rw [Finset.prod_insert new,mul_left_comm,Nat.totient_mul cop,Nat.totient_prime prime]
    apply Nat.Coprime.mul_right _ (ih rest)
    apply (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr
    omega

/-- There is one cyclotomic order of degree coprime to three accounting
for all powers 2,4,6,8,10,12 of all the prime representatives at once. -/
theorem cubic_twist_prime_orders {N : ℕ} [NeZero N] (dvd : 3 ∣ N) :
    ∃ (p : (ZMod N)ˣ → ℕ) (M : ℕ),0<M ∧ Nat.Coprime 3 M.totient ∧
      (∀ u, ((p u:ℕ):ZMod N)=u ∨ ((p u:ℕ):ZMod N)= -u) ∧
      ∀ (r : ℕ),1≤r → r≤6 → ∀ u,2*r*p u ∣ M := by
  classical
  choose p large prime mod same using fun u : (ZMod N)ˣ => prime_representative_mod_three dvd u 120
  let S := Finset.univ.image p
  have hs : ∀ q∈S,120<q ∧ q.Prime ∧ q%3=2 := by
    rintro q hq
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨large u,prime u,mod u⟩
  refine ⟨p,120*∏ q∈S,q,Nat.mul_pos (by decide) (Finset.prod_pos (fun q hq => by
    have bound := (hs q hq).1;omega)),coprime_three_totient_prime_product S hs,same,?_⟩
  intro r low high u
  exact Nat.mul_dvd_mul (by interval_cases r <;> decide)
    (Finset.dvd_prod_of_mem id (Finset.mem_image_of_mem p (Finset.mem_univ u)))

end CatLib
