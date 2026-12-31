/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:21:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntegralPairing

/-! # Connected finite free actions over a normal base give integral extensions of domains -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace FreeAction

variable {A B G J : Type} [CommRing A] [CommRing B] [Algebra A B] [Group G]
    [MulSemiringAction G B] [Fintype J] {a b : J → B}
    [IsDomain A] [IsIntegrallyClosed A]

open Polynomial

omit [IsIntegrallyClosed A] in
theorem cut [IsReduced B] {x : B} (h : IsIntegral A x) :
    ∃ (d : B) (c : A), c ≠ 0 ∧ x * d = 0 ∧ ∀ b, x * b = 0 → d * b = c • b := by
  obtain ⟨p,m,e⟩ := h
  obtain ⟨q,t,r⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p m.ne_zero 0
  change aeval x p = 0 at e
  rw [t,map_mul,map_pow,map_sub,aeval_X,map_zero,map_zero,sub_zero] at e
  refine ⟨aeval x q,q.eval 0,fun z => r (dvd_iff_isRoot.mpr z),?_,?_⟩
  · refine IsReduced.eq_zero _ ⟨p.rootMultiplicity 0 + 1,?_⟩
    rw [mul_pow,pow_succ' x,pow_succ' (aeval x q),mul_assoc,← mul_assoc (x ^ _),e,zero_mul,mul_zero]
  intro b z
  obtain ⟨u,v⟩ := X_sub_C_dvd_sub_C_eval (p := q) (a := 0)
  have s := congrArg (aeval x) v
  rw [map_sub,aeval_C,map_mul,map_sub,aeval_X,map_zero,map_zero,sub_zero] at s
  rw [Algebra.smul_def,← sub_eq_zero,← sub_mul,s,mul_right_comm,z,zero_mul]

variable [Fintype G] [IsGaloisGroup G A B] [FaithfulSMul A B]

omit [IsIntegrallyClosed A] in
theorem Pair.cancel (h : Pair G a b) {c : A} (ne : c ≠ 0) :
    Injective (fun x : B => c • x) := by
  intro x y e
  rw [← h.dual (A := A) x,← h.dual (A := A) y]
  refine Finset.sum_congr rfl fun i _ => ?_
  have z := congrArg (fun t => tr A G (b i * t)) e
  simp only [mul_smul_comm,map_smul,smul_eq_mul] at z
  rw [mul_left_cancel₀ ne z]

include A in
theorem domain [IsReduced B] [Nontrivial B] (free : Free G B)
    (trivial : ∀ x : B, x*x = x → x = 0 ∨ x = 1) : IsDomain B := by
  obtain ⟨J,_,a,b,h⟩ := delta free
  have h : Pair G a b := h
  have := Algebra.IsInvariant.isIntegral A B G
  refine (isDomain_iff_noZeroDivisors_and_nontrivial B).mpr ⟨⟨?_⟩,inferInstance⟩
  intro x y xy
  obtain ⟨d,c,ne,e,t⟩ := cut (Algebra.IsIntegral.isIntegral (R := A) x)
  obtain ⟨v,rfl⟩ := h.split ne ((t d e).trans (Algebra.smul_def c d))
  have inj := h.cancel ne
  have id : v*v = v := by
    apply inj
    apply inj
    simpa only [smul_mul_assoc,mul_smul_comm] using t _ e
  rcases trivial v id with rfl|rfl
  · right
    apply inj
    simp only [smul_zero,zero_mul] at t
    exact (t _ xy).symm.trans (smul_zero c).symm
  · left
    apply inj
    simpa only [mul_smul_comm,mul_one,smul_zero] using e

end FreeAction

end CatLib.Frobenius.External.Companion.Specialization
