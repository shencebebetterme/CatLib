/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:30:58 +08:00
-/
import CatLib.Models.SlTwo.OddTwistIrreducible
import CatLib.Models.SlTwo.FourPuncturesAMU

/-! # Twists at a primitive tenth root -/

open CatLib SlTwo SlTwo.Bracket Polynomial

variable {A : ℂˣ} (h : IsPrimitiveRoot A 10)
include h

-- Both colours survive the Chebyshev relations and are distinguished
-- by their twists.
example : twistValue A 0 ≠ twistValue A 1 := by
  intro he
  have hinj := injOn_twistValue (m := 2) h (by decide)
  have h01 : 0 = 1 := hinj (by simp) (by simp) he
  contradiction

example {i : ℕ} (hi : i < 2) :
    ∃ P : ℂ[X], aeval (twistValue A i) P = loopEigen A i := by
  obtain ⟨hS,hC⟩ := chebyshev_loopEigen (m := 2) h hi
  obtain ⟨P,hP⟩ := exists_aeval_oddTwistPolynomial (m := 2) h hS hC (by decide)
  rw [← eval_oddTwistPolynomial (m := 2) h hi,← Polynomial.coe_aeval_eq_eval]
  exact ⟨P,hP⟩

example : (oddTwistPolynomial A 2).eval (FourPunctures.loop (A : ℂ)) = 1 := by
  have h0 := eval_oddTwistPolynomial (m := 2) h (j := 0) (by decide)
  simpa [loopEigen,twistValue] using h0

example {V : Type*} [AddCommGroup V] [Module ℂ V] {x y z : Module.End ℂ V}
    (hS : aeval x (Chebyshev.S ℂ 4) = 0)
    (hC : aeval x (Chebyshev.C ℂ 5 + 2) = 0)
    (hs : IsTwistStep A x y z) :
    ∃ u : (Module.End ℂ V)ˣ, u.val * y = z * u.val ∧ u.val ^ 10 = 1 := by
  obtain ⟨u,hu⟩ := isUnit_aeval_oddTwistPolynomial (m := 2) h hS hC
  refine ⟨u,?_⟩
  rw [hu]
  exact ⟨hs.intertwines (m := 2) h (by decide) hS hC,
    aeval_oddTwistPolynomial_pow (m := 2) h hS hC⟩

#print axioms Polynomial.aeval_mul_of_spectral
#print axioms CatLib.SlTwo.Bracket.twistValue_casimir
#print axioms CatLib.SlTwo.Bracket.injOn_sq_loopEigen_of_odd
#print axioms CatLib.SlTwo.Bracket.chebyshev_loopEigen
#print axioms CatLib.SlTwo.Bracket.aeval_oddTwistPolynomial_pow
#print axioms CatLib.SlTwo.Bracket.aeval_oddTwistPolynomial_mul
#print axioms CatLib.SlTwo.Bracket.exists_aeval_oddTwistPolynomial
#print axioms CatLib.ProjectiveRep.eq_smul_of_intertwines
#print axioms CatLib.SlTwo.Bracket.irreducible_of_odd_twists
#print axioms CatLib.SlTwo.Bracket.irreducible_of_curve_relations
