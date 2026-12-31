/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:46:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CofinalGauss
public import Mathlib.RingTheory.MvPolynomial.Basic

/-! # Extracting a largest coefficient over a Gauss valuation -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

open MvPolynomial IsLocalRing
variable {J k N : Type} [Field k] [Field N] [Algebra k N]
    {V : ValuationSubring k} {W : ValuationSubring N} {z : J → N} {x : N}
    {p q : MvPolynomial J k}
namespace Gauss
variable (g : Gauss V W z)
include g

theorem coefficient (p : MvPolynomial J k) (d) :
    W.valuation (algebraMap k N (p.coeff d)) ≤ W.valuation (aeval z p) := by
  by_cases e : p = 0
  · simp [e]
  obtain ⟨c,u,_,r,w⟩ := primitive V e
  rw [r,coeff_C_mul,coeff_map,map_mul,map_mul,map_mul,aeval_C,evaluate_map,map_mul,g.norm_one w,mul_one]
  exact mul_le_of_le_one_right zero_le ((W.valuation_le_one_iff _).mpr (g.spec _))

theorem pivot (n : p ≠ 0) :
    ∃ d, p.coeff d ≠ 0 ∧
      W.valuation (aeval z p) = W.valuation (algebraMap k N (p.coeff d)) := by
  obtain ⟨c,u,nc,r,w⟩ := primitive V n
  obtain ⟨d,m⟩ := (support_nonempty.mpr w)
  have e := mem_support_iff.mp m
  rw [coeff_map] at e
  have ne : V.subtype (u.coeff d) ≠ 0 := fun t =>
    e (by rw [show u.coeff d = 0 from Subtype.ext t,map_zero])
  refine ⟨d,by rw [r,coeff_C_mul,coeff_map]; exact mul_ne_zero nc ne,?_⟩
  rw [r,coeff_C_mul,coeff_map,map_mul,map_mul,map_mul,aeval_C,evaluate_map,g.norm_one w]
  exact congrArg (_ * ·) (g.unit_const e).symm

theorem projection {d : J →₀ ℕ} (n : p.coeff d ≠ 0)
    (e : W.valuation (aeval z p) = W.valuation (algebraMap k N (p.coeff d)))
    (q : MvPolynomial J k) :
    W.valuation (aeval z (q - (q.coeff d / p.coeff d) • p)) ≤ W.valuation (aeval z q) := by
  rw [map_sub,map_smul,Algebra.smul_def,map_div₀]
  apply (W.valuation.map_sub _ _).trans
  rw [map_mul,map_div₀,e,div_mul_cancel₀ _ (W.valuation.ne_zero_iff.mpr
    ((map_ne_zero_iff _ (algebraMap k N).injective).mpr n))]
  exact max_le le_rfl (g.coefficient q d)

end Gauss

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
