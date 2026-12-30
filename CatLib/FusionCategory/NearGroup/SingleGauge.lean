/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:43:25 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.WeylRelabel
public import CatLib.FusionCategory.NearGroup.ReducedTransition

/-! # Scalar data are insensitive to the common scale of a character basis -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open Matrix
open scoped Classical Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I M G D : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Unique D] {N : Rules I M}
  (S : NearGroup N G) (R : N.Recoupling ℂ) (coord : G × D ≃ M)
  (U : (Matrix D D ℂ)ˣ)

set_option quotPrecheck false
local notation "T" => S.reducedGauge coord U • R

theorem reduced_scalars : S.scalars (T) coord = S.scalars R coord := by
  have nz : U.val default default ≠ 0 :=
    (U.isUnit.map (Matrix.uniqueRingEquiv : Matrix D D ℂ ≃+* ℂ)).ne_zero
  apply Scalars.ext
  · intro i j
    exact congrFun (congrFun (S.reduced_gXg R (coord := coord) U) i) j
  · intro i
    apply mul_right_cancel₀ nz
    rw [mul_comm ((S.scalars R coord).phase i)]
    simpa only [Matrix.mul_apply,Fintype.sum_unique] using!
      congrArg (fun H => H default default) (S.reduced_phaseAction R (coord := coord) U i)
  · apply mul_right_cancel₀ nz
    rw [mul_comm (S.scalars R coord).turn]
    simpa only [Matrix.mul_apply,Fintype.sum_unique] using!
      congrArg (fun H => H default default) (S.reduced_rotation R (coord := coord) U)
  · exact S.reduced_vacuum R (coord := coord) U
  · intro i
    apply mul_right_cancel₀ (mul_ne_zero nz nz)
    rw [mul_comm ((S.scalars R coord).core i)]
    simpa only [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_unique,kroneckerMap_apply] using!
      congrArg (fun H => H (default,default) (default,default))
        (S.reduced_core R (coord := coord) U i)

theorem reduced_capValue :
    S.capValue (T) coord = (U.val default default) ^ 2 * S.capValue R coord := by
  rw [capValue,S.reduced_pairing]
  simp only [Matrix.mul_apply,Fintype.sum_unique,transpose_apply,capValue]
  ring

theorem scale_match {w v : ℂ} (hw : w ≠ 0) (hv : v ≠ 0) :
    ∃ U : (Matrix D D ℂ)ˣ, (U.val default default) ^ 2 * w = v := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (v / w) (show 0 < 2 by decide)
  have nz : z ≠ 0 := by
    intro eq
    rw [eq,zero_pow two_ne_zero] at hz
    exact div_ne_zero hv hw hz.symm
  let u := Units.mk0 z nz
  let F : ℂ ≃+* Matrix D D ℂ := Matrix.uniqueRingEquiv.symm
  refine ⟨Units.map F.toMonoidHom u,?_⟩
  change z ^ 2 * w = v
  exact (eq_div_iff hw).mp hz

end CatLib.FusionMultiplicity.NearGroup
