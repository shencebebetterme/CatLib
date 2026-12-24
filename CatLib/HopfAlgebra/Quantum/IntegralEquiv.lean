/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:16:10 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.IntegralContraction
public import CatLib.HopfAlgebra.Quantum.DrinfeldConjugation

/-! # Drinfeld’s correction to the integral isomorphism
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasitriangularStructure
open HopfAlgebra Coalgebra Module
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
local notation "B" => H ⊗[k] H
local notation "σ" => Algebra.TensorProduct.comm k H H
local notation "S" => antipode k (A := H)
open TwistedBy
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "ε" => Bialgebra.counitAlgHom k H
local notation "Φ" => fun t => firstLeg (comul (R := k) t)
variable {t : H}
variable (q : QuasitriangularStructure k H)
local notation "u₀" => q.drinfeldUnit

theorem counit_drinfeldUnit : (ε) (u₀).val = 1 := by
  have h (z : B) : (ε) (leftAction (k := k) 1 ((σ) z)) = (ε) (counitLast z) := by
    induction z with
    | tmul x y =>
      rw [Algebra.TensorProduct.comm_tmul, leftAction_tmul, mul_one, map_mul]
      change counit (R := k) ((S) y) * (ε) x = (ε) ((ε) y • x)
      rw [counit_antipode, map_smul, smul_eq_mul]
      rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [q.drinfeldUnit_val, h, q.counitLast_R, map_one]

variable [FiniteDimensional k H] (ht : t ∈ leftIntegrals (Bialgebra.counitAlgHom k H)) (nt : t ≠ 0)

/-- The linear map `φ ↦ (φ ⊗ id)(Δt) u` in FGS Proposition 5.7. -/
def integralEquiv : Dual k H ≃ₗ[k] H :=
  LinearEquiv.ofBijective ((LinearMap.mulRight k (u₀).val).comp ((Φ) t))
    ((u₀).mulRight.bijective.comp (integral_bijective ht nt))

theorem integralEquiv_apply (φ : Dual k H) : q.integralEquiv ht nt φ = (Φ) t φ * (u₀).val := rfl

theorem integralEquiv_counit (hr : t ∈ rightIntegrals (ε)) :
    q.integralEquiv ht nt (counit (R := k)) = t := by
  rw [integralEquiv_apply, integral_counit, hr, counit_drinfeldUnit, one_smul]

theorem integralEquiv_action (hr : t ∈ rightIntegrals (ε)) (φ : Dual k H) (a b : H) :
    q.integralEquiv ht nt ((φ.comp (LinearMap.mulRight k ((S) ((S) b)))).comp
      (LinearMap.mulLeft k ((S) a))) =
      a * q.integralEquiv ht nt φ * (S) b := by
  rw [integralEquiv_apply, integral_left ht, integral_right hr, integralEquiv_apply,
    q.antipode_sq_conjugate ((S) b)]
  simp only [mul_assoc, (u₀).inv_val, mul_one]

end CatLib.QuasitriangularStructure
