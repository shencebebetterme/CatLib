/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:48:47 +08:00
-/
module

public import CatLib.Models.NearGroupFour.Coefficients
public import CatLib.FusionCategory.FusionMultiplicity.PentagonTransport
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Eighth-root phases on the common integral coefficients

Rotation by ξ is a signed permutation. This gives the phase action
required for relabeling the four edges at a vertex of the pentagon.
-/

@[expose] public section
namespace CatLib.NearGroupFour.Coeff
set_option maxHeartbeats 850000

theorem times_raw (x y : R) : times x y = raw x y := by
  unfold times
  split
  · next h => rcases h with rfl|rfl <;> simp [raw,prod,gaussian,quarter,Prod.ext_iff]
  · simp [withR_apply]

theorem prod_comm (x y : L) : prod x y = prod y x := by
  ext <;> simp [prod,gaussian,quarter] <;> ring

theorem prod_eighth (x y : L) : prod (eighth x) y = eighth (prod x y) := by
  ext <;> simp [prod,gaussian,quarter,eighth] <;> ring

theorem eighth_add (x y : L) : eighth (x + y) = eighth x + eighth y := by
  ext <;> simp [eighth,quarter,add_comm]

theorem times_comm (x y : R) : times x y = times y x := by
  rw [times_raw,times_raw]
  simp [raw,prod_comm,add_comm]

theorem phase_left (x y : R) : times (phase x) y = phase (times x y) := by
  rw [times_raw,times_raw]
  have e (x : L) : prod square (eighth x) = eighth (prod square x) := by
    rw [prod_comm,prod_eighth,prod_comm x]
  simp [raw,phase,prod_eighth,e,eighth_add]

theorem phase_right (x y : R) : times x (phase y) = phase (times x y) := by
  rw [times_comm,phase_left,times_comm y]

theorem phase_add (x y : R) : phase (x + y) = phase x + phase y := by
  simp [phase,eighth_add]

theorem phase_four (x : R) : phase (phase (phase (phase x))) = -x := by
  ext <;> simp [phase,eighth,quarter]

def act (p : Fin 8) (x : R) := rot p.val x

theorem act_step (p : Fin 8) (x : R) : act (p+1) x = phase (act p x) := by
  fin_cases p <;> simp [act,rot,phase,eighth,quarter,Prod.ext_iff]

private theorem step_index : ∀ p : Fin 7, p.succ = p.castSucc + 1 := by decide +kernel

theorem act_left (p : Fin 8) (x y : R) : times (act p x) y = act p (times x y) := by
  induction p using Fin.induction with
  | zero => rfl
  | succ p ih =>
    rw [step_index,act_step,act_step,phase_left,ih]

theorem act_add (p q : Fin 8) (x : R) : act p (act q x) = act (p+q) x := by
  induction p using Fin.induction with
  | zero => rw [zero_add]; rfl
  | succ p ih =>
    rw [step_index,add_right_comm _ 1,act_step,act_step,ih]

theorem act_times (p q : Fin 8) (x y : R) :
    times (act p x) (act q y) = act (p+q) (times x y) := by
  rw [act_left,times_comm,act_left,times_comm y,act_add]

def rotate (s : Shape) : ((arithmetic s).symbols s).PhaseAction (Fin 8) where
  act := act
  id _ := rfl
  zero p := by fin_cases p <;> simp [act,rot,phase,eighth,quarter]
  add p x y := by
    induction p using Fin.induction with
    | zero => rfl
    | succ p ih =>
      rw [step_index,act_step,act_step,act_step,ih,phase_add]
  times := act_times

end CatLib.NearGroupFour.Coeff
