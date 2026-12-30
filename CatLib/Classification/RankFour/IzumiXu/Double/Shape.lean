/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:49:40 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.NormalForm
public import CatLib.FusionCategory.NearGroup.ReducedTransition

/-! # The two copies of each C₃ character at multiplicity six -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification.Double
open FusionMultiplicity Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

abbrev Copy := Fin 2
abbrev Mat := Matrix Copy Copy ℂ
abbrev Data := Solution .six
abbrev S := shape .six

/-- First coordinate the character, second coordinate the copy. -/
def coord : Group × Copy ≃ Slots .six := (Equiv.prodComm _ _).trans finProdFinEquiv

abbrev Form (R : Data) (ε : ℂ) := Standard .six coord R ε
abbrev act (R : Data) := S.phaseAction R coord
abbrev rot (R : Data) := S.baseRotation R coord
abbrev cap (R : Data) := S.pairingForm R coord
abbrev cup (R : Data) := S.cupForm R coord
abbrev zeta (R : Data) := S.gXg R 1 1
abbrev vac (R : Data) := S.cross R 0 0

abbrev gauge (U : Matˣ) := S.reducedGauge coord U
abbrev rebase (R : Data) (U : Matˣ) := gauge U • R

theorem act_rebase (R : Data) (U : Matˣ) (a : Group) :
    act (rebase R U) a * U.val = U.val * act R a :=
  S.reduced_phaseAction R U a

theorem rot_rebase (R : Data) (U : Matˣ) :
    rot (rebase R U) * U.val = U.val * rot R :=
  S.reduced_rotation R U

theorem cap_rebase (R : Data) (U : Matˣ) :
    cap (rebase R U) = U.val * (cap R * U.valᵀ) :=
  S.reduced_pairing R U

@[simp] theorem zeta_rebase (R : Data) (U : Matˣ) :
    zeta (rebase R U) = zeta R := congrFun (congrFun (S.reduced_gXg (coord := coord) R U) 1) 1

@[simp] theorem vac_rebase (R : Data) (U : Matˣ) :
    vac (rebase R U) = vac R := S.reduced_vacuum R U

variable {R : Data} {ε : ℂ} (h : Form R ε)
include h

theorem act_sq : act R 2 = zeta R • (act R 1 ^ 2) := by
  rw [pow_two]
  exact h.right_addition 1 1

theorem act_cube : act R 1 ^ 3 = 1 := by
  have t := h.right_addition 2 1
  rw [show (2:Group)+1=0 by decide,NearGroup.phaseAction_zero] at t
  have b : S.gXg R 1 2 = zeta R ^ 2 := h.pair 1 2
  change 1 = S.gXg R 1 2 • (act R 2 * act R 1) at t
  rw [b,act_sq h,Matrix.smul_mul,smul_smul,← pow_succ,← pow_succ,h.cubic.cube,one_smul] at t
  exact t.symm

theorem act_det : (act R 1).det = zeta R := by
  have eq := congrArg Matrix.det (h.phaseAction_pairing h.vac 1)
  change (act R 1 * cap R).det = (cap R * (act R 2)ᵀ).det at eq
  have ne := (Matrix.isUnit_iff_isUnit_det _).mp (h.phaseAction_unit 1)
  have w := (Matrix.isUnit_iff_isUnit_det _).mp (h.reduced_units h.vac).2.1
  rw [det_mul,det_mul,mul_comm,det_transpose] at eq
  have e : (act R 1).det = (act R 2).det := mul_left_cancel₀ w.ne_zero eq
  rw [act_sq h,Matrix.det_smul,Fintype.card_fin,det_pow] at e
  apply mul_left_cancel₀ ne.ne_zero
  have c : zeta R ^ 3 = 1 := h.cubic.cube
  linear_combination -zeta R * e - (act R 1).det ^ 2 * c

end CatLib.IzumiXu.Classification.Double
