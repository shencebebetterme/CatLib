/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:53:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LiftedFunctions
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.WittVector.Complete
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-! # Passing from corrections at each precision to one lift -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {R K : Type} [CommRing R] [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {r : R →+* K} {S : Subring K} {x y : R} {n : ℕ}

omit [CharP K p] [Fact p.Prime] in
theorem successive [IsAdicComplete (Ideal.span {(p : R)}) R]
    (d : Reduction p r) (P : ℕ → R → Prop)
    (next : ∀ n x, P n x → ∃ b, P (n+1) (x+(p:R)^(n+1)*b))
    (closed : ∀ n x y, P n x → (p : R)^(n+1) ∣ y-x → P n y)
    (a : R) (h : P 0 a) :
    ∃ y : R, r y = r a ∧ ∀ n, P n y := by
  choose b ok using next
  let u (n : ℕ) : {x // P n x} := Nat.rec (motive := fun i => {x // P i x}) ⟨a,h⟩
    (fun i x => ⟨_,ok i x.val x.property⟩) n
  have eq (n) : (u (n+1)).val = (u n).val + (p:R)^(n+1)*b n (u n).val (u n).property := rfl
  let f : ℕ → R := fun n => (u (n-1)).val
  have c (i j : ℕ) (le : i ≤ j) : (p : R)^i ∣ f j - f i := by
    induction j, le using Nat.le_induction with
    | base => simp
    | succ j le ih =>
      rw [← sub_add_sub_cancel (f (j+1)) (f j)]
      refine dvd_add ((pow_dvd_pow (p : R) le).trans ?_) ih
      cases j with
      | zero => simp
      | succ j =>
        change (p : R)^(j+1) ∣ (u (j+1)).val - (u j).val
        rw [eq,add_sub_cancel_left]
        exact dvd_mul_right _ _
  have pre := IsPrecomplete.prec' (I := Ideal.span {(p : R)}) f
  simp only [smul_eq_mul,Ideal.mul_top,SModEq.sub_mem,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at pre
  obtain ⟨L,g⟩ := pre (fun {i j} le => by rw [← dvd_neg,neg_sub]; exact c i j le)
  have dv (n : ℕ) : (p : R)^(n+1) ∣ L-(u n).val := by
    rw [← dvd_neg,neg_sub]
    exact g (n+1)
  refine ⟨L,?_,fun n => closed _ _ _ (u n).property (dv n)⟩
  rw [← sub_eq_zero,← map_sub,d.ker]
  simpa only [Nat.zero_add,pow_one] using! dv 0

open WittVector in
theorem witt [PerfectRing K p] : Reduction p (constantCoeff (p := p) (R := K)) :=
  ⟨constantCoeff_surjective p,fun x =>
    (mem_span_p_iff_coeff_zero_eq_zero x).symm.trans Ideal.mem_span_singleton⟩

open WittVector in
theorem witt_zero : CharZero (WittVector p K) := by
  rw [CharZero.charZero_iff_forall_prime_ne_zero]
  intro q hq h
  have e := congrArg (constantCoeff (p := p) (R := K)) h
  rw [map_natCast,map_zero,CharP.cast_eq_zero_iff K p] at e
  have eq := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hq).mp e
  subst q
  exact p_nonzero p K h

end CatLib.Frobenius.External.Companion.Specialization
