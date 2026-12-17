/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:49:50 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.TwistHopfAlgebra

/-! # The (quasi)triangular Hopf algebra of EGNO 8.3.14 -/

@[expose] public section
noncomputable section
namespace CatLib.QuasitriangularStructure
open TensorProduct TensorLeg TwistedBy
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    (q : QuasitriangularStructure k H) {J : (H ⊗[k] H)ˣ} (hJ : IsBialgebraTwist k J)

local notation "Δ" => Bialgebra.comulAlgHom k H

theorem R_mul_delta (x : H) : q.R.val * (Δ) x = Algebra.TensorProduct.comm k H H ((Δ) x) * q.R.val := by
  change q.R.val * Coalgebra.comul x = Algebra.TensorProduct.comm k H H (Coalgebra.comul x) * q.R.val
  rw [q.intertwines]
  simp [mul_assoc]

/-- Twisting by any normalized bialgebra cocycle gives the twisted R-matrix
(J₂₁)⁻¹ R J on the actual twisted Hopf algebra. -/
def twist : letI := hopfAlgebra hJ
    QuasitriangularStructure k (TwistedBy J) := by
  letI := hopfAlgebra hJ
  refine ⟨TwistedBy.antipode_bijective hJ q.antipode_bijective, twistR J q.R, ?_, ?_, ?_⟩
  · exact congrArg Units.val (twistR_first (Δ) J q.R (Units.ext (cocycle_legs hJ))
      (Units.ext q.delta_first) q.R_mul_delta)
  · exact congrArg Units.val (twistR_last (Δ) J q.R (Units.ext (cocycle_legs hJ))
      (Units.ext q.delta_last) q.R_mul_delta)
  · exact twistR_intertwines (Δ) J q.R q.intertwines

/-- Triangularity is preserved in both directions. -/
theorem twist_isTriangular_iff :
    letI := hopfAlgebra hJ
    (q.twist hJ).IsTriangular ↔ q.IsTriangular :=
  twistR_isTriangular_iff J q.R

end CatLib.QuasitriangularStructure
