/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:18:25 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Double.FreeVariables

/-! # The last diagonal gauge at multiplicity six -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification.Double
open FusionMultiplicity Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open scoped Kronecker

/-- A diagonal change of basis preserving the hyperbolic pairing. -/
def rescale (u : ℂˣ) : Matˣ :=
  IsUnit.unit (show IsUnit (diagonal ![(u:ℂ),(u:ℂ)⁻¹] : Mat) from by
    rw [Matrix.isUnit_iff_isUnit_det,det_diagonal,Fin.prod_univ_two]
    simp [u.ne_zero])

theorem rescale_val (u : ℂˣ) : (rescale u).val = diagonal ![(u:ℂ),(u:ℂ)⁻¹] := rfl

theorem rescale_pos {R : Data} {η : ℂ} (h : Positioned R .basic η) (u : ℂˣ) :
    Positioned (rebase R (rescale u)) .basic η := by
  refine ⟨h.reduced _,h.valid,h.root.trans (zeta_rebase _ _).symm,?_,?_,?_⟩
  · rw [zeta_rebase]
    apply (rescale u).isUnit.mul_left_inj.mp
    rw [act_rebase,h.diagonal,rescale_val,action,diagonal_mul_diagonal,diagonal_mul_diagonal]
    simp only [mul_comm]
  · rw [zeta_rebase]
    apply (rescale u).isUnit.mul_left_inj.mp
    rw [rot_rebase,h.turn,rescale_val,Choice.rotation,
      diagonal_mul_diagonal,diagonal_mul_diagonal]
    simp only [mul_comm]
  · rw [cap_rebase,h.pairing,rescale_val,diagonal_transpose]
    ext i j
    rw [diagonal_mul,mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      simp [Choice.basic,Choice.form,Choice.sign,hyperbolic,u.ne_zero]

theorem rescale_coordinate (R : Data) (u : ℂˣ) :
    point (rebase R (rescale u)) 21 = (u:ℂ)^4 * point R 21 := by
  have e := S.reduced_core (coord := coord) R (rescale u) 1
  rw [rescale_val,diagonal_kronecker_diagonal] at e
  have q := congrFun (congrFun e (0,0)) (1,1)
  rw [mul_diagonal,diagonal_mul] at q
  change S.reducedCore (rebase R (rescale u)) coord 1 0 0 1 1 * ((u:ℂ)⁻¹ * (u:ℂ)⁻¹) =
    ((u:ℂ) * u) * S.reducedCore R coord 1 0 0 1 1 at q
  have w : S.reducedCore (rebase R (rescale u)) coord 1 0 0 1 1 =
      (u:ℂ)^4 * S.reducedCore R coord 1 0 0 1 1 := by
    have n := u.ne_zero
    field_simp at q
    linear_combination q
  change (vac (rebase R (rescale u)))⁻¹ *
    S.reducedCore (rebase R (rescale u)) coord 1 0 0 1 1 =
      (u:ℂ)^4 * ((vac R)⁻¹ * S.reducedCore R coord 1 0 0 1 1)
  rw [w,vac_rebase,mul_left_comm]

theorem Positioned.matching {R T : Data} {η θ : ℂ}
    (h : Positioned R .basic η) (k : Positioned T .basic θ)
    (v : vac R = vac T) (z : zeta R = zeta T) : ∃ u : ℂˣ, rebase R (rescale u) = T := by
  obtain ⟨a,p⟩ := IsAlgClosed.exists_pow_nat_eq (point T 21 / point R 21)
    (show 0 < 4 by decide)
  have n : a ≠ 0 := fun w =>
    div_ne_zero k.balanced.nonzero h.balanced.nonzero (by rw [← p,w]; norm_num)
  let u := Units.mk0 a n
  refine ⟨u,(rescale_pos h u).unique k ((vac_rebase _ _).trans v)
    ((zeta_rebase _ _).trans z) ?_⟩
  rw [rescale_coordinate]
  exact (congrArg (· * point R 21) p).trans (div_mul_cancel₀ _ h.balanced.nonzero)

end CatLib.IzumiXu.Classification.Double
