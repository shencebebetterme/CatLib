/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:18:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.StationaryResidues

/-! # Maximizing a prescribed valuation on a finite orbit -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}


variable [Finite G] {F : IntermediateField k N}

theorem dominant (gal : Over ρ F) (a : ManyUnits ρ U) (x : N) (nz : x ≠ 0) :
    ∃ z, U.valuation z = U.valuation x ∧ ∀ g, U.valuation (ρ g z) ≤ U.valuation x := by
  have := gal.algebraic
  obtain ⟨n,b,p,q⟩ := ValuedDescent.value_power
    (Algebra.IsAlgebraic.isAlgebraic (R := F) x) nz U
  change U.valuation (x^n) = U.valuation b.val at q
  have bp : 0 < U.valuation b.val := q ▸ (U.valuation.pos_iff.mpr (pow_ne_zero _ nz))
  let d := x^n/b.val
  obtain ⟨c,m,u,f⟩ := a.shift d
  have eq : U.valuation d = 1 := by unfold d; rw [map_div₀,q,div_self bp.ne']
  have r : U.valuation (d+c) = 1 :=
    le_antisymm ((U.valuation.map_add _ _).trans (max_le eq.le u.le)) (by simpa using f 1)
  refine ⟨x/(d+c),by rw [map_div₀,r,div_one],fun g => ?_⟩
  rw [map_div₀,map_add,m g,map_div₀,div_le_iff₀ (zero_lt_one.trans_le (f g))]
  have h : U.valuation (ρ g d) ≤ U.valuation (ρ g d+c) := by
    have e := U.valuation.map_add (ρ g d+c) (-c)
    rwa [add_neg_cancel_right,Valuation.map_neg,u,max_eq_left (f g)] at e
  have bfix := (gal.fixed _).mpr b.2
  have e : U.valuation (ρ g x) ^ n = U.valuation x ^ n * U.valuation (ρ g d) := by
    unfold d
    rw [map_div₀,map_pow,bfix g,map_div₀,map_pow,← map_pow U.valuation x,q,
      mul_div_cancel₀ _ bp.ne']
  rw [← pow_le_pow_iff_left₀ zero_le zero_le p.ne',e,mul_pow]
  exact mul_le_mul_of_nonneg_left (h.trans (le_self_pow₀ (f g) p.ne')) zero_le

theorem strict_outside [IsAlgClosed k] (gal : Over ρ (fixedField k (pt t)))
    (h : constants k U) (small : U.valuation t < 1) (x : N) (nz : x ≠ 0) :
    ∃ z, U.valuation z = U.valuation x ∧ ∀ g, ¬stationary ρ U g →
      U.valuation (ρ g z) < U.valuation z := by
  obtain ⟨d,b,v,q⟩ := separator gal h small
  obtain ⟨y,eq,m⟩ := dominant gal ((h.divisor small).many gal.constants) x nz
  refine ⟨d*y,by rw [map_mul,v,eq,one_mul],fun g a => ?_⟩
  rw [map_mul,map_mul,map_mul,v,eq]
  exact (mul_le_mul_of_nonneg_left (m g) zero_le).trans_lt
    (mul_lt_mul_of_pos_right (q g a) (U.valuation.pos_iff.mpr nz))

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
