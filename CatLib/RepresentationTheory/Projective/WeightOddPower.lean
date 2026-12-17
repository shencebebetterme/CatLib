/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:06:25 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.WeightTrace
public import CatLib.RepresentationTheory.Projective.WeightDeterminant

/-! # Killing the scalar commutator on the moved summand

If an odd power of one automorphism times a power of the other is
regular, the trace test kills an odd power of the commutator. Its
order divides the dimension of the algebra, a power of two.
-/

@[expose] public section
namespace CatLib.ProjectiveRep
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A K P : Subgroup E} {χ : E → kˣ}
variable {D : Type*} [Ring D] [Algebra k D]
namespace WeightModel

variable (M : WeightModel G A χ D)

namespace Implements

variable {M : WeightModel G A χ D} {x y : E} {u v : Dˣ}
variable [Finite E] [Nontrivial D]

omit [Nontrivial D] in
private theorem pow_scalar {a b : D} {c : k} (h : a*b = c • (b*a)) (m n : ℕ) :
    a^m*b^n*b = c^m • (b*(a^m*b^n)) := by
  have e : a^m*b = c^m • (b*a^m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc,
        mul_assoc, pow_succ, mul_comm (c^m), mul_smul]
  rw [mul_assoc, ← pow_succ, pow_succ', ← mul_assoc, e, smul_mul_assoc, mul_assoc]

theorem commute_of_regular_power (i : M.Implements K x u) (j : M.Implements K y v)
    (w : InvariantWeight G A χ) (ak : A ≤ K) (kg : K ≤ G) (full : NoRegularCosets K A χ)
    (ord : (Nat.card G : k) ≠ 0) (exp : ∀ b ∈ K, b^2 ∈ A)
    (hx : x ∈ G) (hy : y ∈ G) (nx : x ∈ normalizer (K : Set E))
    (ny : y ∈ normalizer (K : Set E)) (comm : ⁅x,y⁆ ∈ A)
    {m n : ℕ} (odd : Odd m) (reg : RegularOver K A χ (x^m*y^n)) :
    Commute (u : D) (v : D) := by
  obtain ⟨c, h⟩ := i.scalar_commutator j w.le kg full ord nx ny comm
  have act := (i.pow kg nx m).mul (j.pow kg ny n) kg ((normalizer _).pow_mem ny n)
  have hit := act.trace_ne w kg full ord (G.mul_mem (G.pow_mem hx m) (G.pow_mem hy n)) reg
  let a := u^m*v^n
  have rel : (a : D) * v = c^m • ((v : D) * a) := by
    simpa only [a, Units.val_mul, Units.val_pow_eq_pow_val] using pow_scalar h m n
  have eq := (act.commute_of_trace j w kg hy hit rel).eq
  have pow : c^m = 1 := by
    apply smul_left_injective k (show (v : D) * a ≠ 0 from (v*a).ne_zero)
    dsimp only
    rw [one_smul, ← rel]
    exact eq
  exact h.trans (by rw [M.scalar_of_odd w ak kg exp u v i.mem j.mem h odd pow, one_smul])

theorem commute_of_regular_alternative (i : M.Implements K x u) (j : M.Implements K y v)
    (w : InvariantWeight G A χ) (ak : A ≤ K) (kg : K ≤ G) (full : NoRegularCosets K A χ)
    (ord : (Nat.card G : k) ≠ 0) (exp : ∀ b ∈ K, b^2 ∈ A)
    (hx : x ∈ G) (hy : y ∈ G) (nx : x ∈ normalizer (K : Set E))
    (ny : y ∈ normalizer (K : Set E)) (comm : ⁅x,y⁆ ∈ A)
    (alt : ∃ m n : ℕ, Odd m ∧ (RegularOver K A χ (x^m*y^n) ∨ RegularOver K A χ (y^m*x^n))) :
    Commute (u : D) (v : D) := by
  obtain ⟨m, n, odd, reg | reg⟩ := alt
  · exact i.commute_of_regular_power j w ak kg full ord exp hx hy nx ny comm odd reg
  · have rev : ⁅y,x⁆ ∈ A := by rw [← commutatorElement_inv]; exact A.inv_mem comm
    exact (j.commute_of_regular_power i w ak kg full ord exp hy hx ny nx rev odd reg).symm

end Implements

end WeightModel
end CatLib.ProjectiveRep
