/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:44:15 +08:00
-/
module

public import CatLib.NumberTheory.QuadraticPhase.Odd

/-! # Factoring cyclic quadratic sums at coprime moduli -/

@[expose] public section
noncomputable section
namespace CatLib.QuadraticPhase
open AddChar Complex
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n : ℕ} [NeZero n]

variable {m : ℕ} [NeZero m] {w : ℂ}

def series (n : ℕ) (w : ℂ) : ℂ := ∑ i ∈ Finset.range n, w^(i^2)

theorem at_nat (h : w^n = 1) (i : ℕ) :
    zmodChar n h ((i:ZMod n)^2) = w^(i^2) := by
  rw [← Nat.cast_pow,zmodChar_apply']

theorem at_val (h : w^n = 1) (i : ZMod n) :
    zmodChar n h (i^2) = w^(i.val^2) := by
  simpa using at_nat h i.val

theorem eval (h : w^n = 1) : series n w = gauss (zmodChar n h) := by
  rw [series,← Fin.sum_univ_eq_sum_range,gauss]
  apply Fintype.sum_equiv (ZMod.finEquiv n).toEquiv
  intro i
  change w ^ (i.val^2) = zmodChar n h ((ZMod.finEquiv n i)^2)
  rw [at_val]
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => rfl

theorem odd (h : Odd n) (p : IsPrimitiveRoot w n) :
    series n w = (-1:ℂ)^(n/2) * conj (series n w) := by
  rw [eval p.pow_eq_one]
  exact odd_phase h (zmodChar_primitive_of_primitive_root _ p)

def pair (u : ZMod m × ZMod n) : ZMod (m*n) :=
  ((n*u.1.val + m*u.2.val : ℕ) : ZMod (m*n))

theorem pair_bijective (e : m.Coprime n) : Function.Bijective (pair (m:=m) (n:=n)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp⟩
  intro a b h
  have l := congrArg (ZMod.castHom (dvd_mul_right m n) (ZMod m)) h
  have r := congrArg (ZMod.castHom (dvd_mul_left n m) (ZMod n)) h
  simp only [pair,map_natCast] at l r
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,ZMod.natCast_zmod_val,
    zero_mul,zero_add,add_zero] at l r
  exact Prod.ext (((ZMod.isUnit_iff_coprime n m).mpr e.symm).mul_right_inj.mp l)
    (((ZMod.isUnit_iff_coprime m n).mpr e).mul_right_inj.mp r)

theorem factor (p : IsPrimitiveRoot w (m*n)) (e : m.Coprime n) :
    series (m*n) w = series m (w^(n^2)) * series n (w^(m^2)) := by
  have a : (w^(n^2))^m = 1 := by
    rw [← pow_mul,show n^2*m = m*n*n by ring,pow_mul,p.pow_eq_one,one_pow]
  have b : (w^(m^2))^n = 1 := by
    rw [← pow_mul,show m^2*n = m*n*m by ring,pow_mul,p.pow_eq_one,one_pow]
  rw [eval p.pow_eq_one,eval a,eval b,gauss,gauss,gauss,
    Finset.sum_mul_sum,← Fintype.sum_prod_type']
  symm
  apply Fintype.sum_equiv (Equiv.ofBijective _ (pair_bijective e))
  intro u
  change _ = zmodChar _ _ ((pair u)^2)
  rw [pair,at_nat,at_val,at_val,← pow_mul,← pow_mul,← pow_add,
    show (n*u.1.val+m*u.2.val)^2 = n^2*u.1.val^2+m^2*u.2.val^2 + m*n*(2*u.1.val*u.2.val) by ring,
    pow_add w _ (m*n*(2*u.1.val*u.2.val)),pow_mul w (m*n),p.pow_eq_one,one_pow,mul_one]

end CatLib.QuadraticPhase
