/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:51:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SemilinearLift

/-! # The prime Frobenius on a chart over a finite extension

An automorphism raising constants to the t-th power while keeping the
variables fixed has e-th iterate a deck transformation over the field
of t^e elements. On algebraic constants this iterate is exactly
arithmetic Frobenius.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace NormalExtension
open MvPolynomial
variable {J k : Type} [Field k] [Finite k] {P : NormalExtension (MvPolynomial J k)}
    {C : Constants P k} {D : MvPolynomial J k} {t e : ℕ} [Fact t.Prime] [CharP k t]

def coefficients (J k : Type) [Field k] (t : ℕ) [Fact t.Prime] [CharP k t] :
    MvPolynomial J k →+* MvPolynomial J k := MvPolynomial.map (_root_.frobenius k t)

theorem coefficient_power (J : Type) (size : Nat.card k = t^e) :
    coefficients J k t ^ e = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro a
    have sem : Function.Semiconj (MvPolynomial.C (σ := J))
        (_root_.frobenius k t) (coefficients J k t) :=
      fun a => (MvPolynomial.map_C _ a).symm
    let := Fintype.ofFinite k
    rw [RingHom.coe_pow,← sem.iterate_right e a,← RingHom.coe_pow,← iterateFrobenius_eq_pow,
      iterateFrobenius_def,← size,Nat.card_eq_fintype_card,FiniteField.pow_card]
    rfl
  intro j
  rw [RingHom.coe_pow]
  exact Function.iterate_fixed (show coefficients J k t (X j) = X j from map_X _ _) _

structure PrimeAction (C : Constants P k) (t : ℕ) [Fact t.Prime] [CharP k t] where
  f : P.S →+* P.S
  inj : Function.Injective f
  base : ∀ a, f (algebraMap _ _ a) = algebraMap _ _ (coefficients J k t a)
  constant : ∀ b, f (C.i b) = C.i (b ^ t)

theorem prime_action (J k : Type) [Field k] [Finite k] (t : ℕ) [Fact t.Prime] [CharP k t] :
    Nonempty (PrimeAction (constants (algebraMap k (MvPolynomial J k))) t) := by
  let u := frobeniusEquiv k t
  have : CharP (AlgebraicClosure k) t := charP_of_injective_algebraMap
    (algebraMap k (AlgebraicClosure k)).injective t
  let v := frobeniusEquiv (AlgebraicClosure k) t
  obtain ⟨f,h,b,c⟩ := lift_with_constants (algebraMap k (MvPolynomial J k))
    (MvPolynomial.eval (fun _ => 0)) (mapEquiv J u) u v
    (fun a => MvPolynomial.map_C _ _) (fun a => (map_pow (algebraMap k (AlgebraicClosure k)) a t).symm)
  exact ⟨⟨f,h,b,c⟩⟩

namespace PrimeAction
variable (T : PrimeAction C t)

omit [Finite k] in
theorem on_base (n : ℕ) (a : MvPolynomial J k) :
    (T.f^n) (algebraMap _ _ a) = algebraMap _ _ ((coefficients J k t ^ n) a) := by
  have sem : Function.Semiconj (algebraMap _ P.S) (coefficients J k t) T.f :=
    fun a => (T.base a).symm
  rw [RingHom.coe_pow,RingHom.coe_pow]
  exact (sem.iterate_right n a).symm

omit [Finite k] in
theorem on_constants (n : ℕ) (b) : (T.f^n) (C.i b) = C.i (b ^ (t^n)) := by
  rw [RingHom.coe_pow]
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,T.constant,← pow_mul,pow_succ]

theorem deck (size : Nat.card k = t^e) :
    ∃ a : P.G, C.degree a = frobenius ∧ ∀ s, a • s = (T.f^e) s := by
  let j := algebraMap P.S (FractionRing P.S)
  obtain ⟨a,h⟩ := P.transitive (j.comp (T.f^e)) j (by
    intro x
    rw [RingHom.comp_apply,T.on_base,coefficient_power J size]
    rfl)
  have act (s) : a • s = (T.f^e) s := IsFractionRing.injective P.S _ (h s)
  refine ⟨a,?_,act⟩
  apply C.unique
  intro x
  have fr := profinitePower_at (k := k) 1 x
  rw [pow_one,pow_one,size] at fr
  rw [C.acts,act,T.on_constants,fr]

end PrimeAction
end NormalExtension
end CatLib.Frobenius.External.Companion.Affine
