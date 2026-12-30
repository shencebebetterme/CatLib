/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:59:39 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Double.NormalForm

/-! # Two copies of the same projective character -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification.Double
open FusionMultiplicity Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {R : Data} {ε : ℂ}

theorem unpaired_scalar (a : act R 1 = action (zeta R) false 1) (U : Matˣ) :
    U.val * act R 1 = action (zeta R) false 1 * U.val := by
  rw [a,action_one,ite_eq_right (by decide),Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]

theorem unpaired_rotation (i j : Group) (η : ℂ) (b : Bool) (s : ε = if b then -1 else 1) :
    Choice.rotation ⟨b,false,i,j⟩ (zeta R) η =
      diagonal ![factor R ε * phase (zeta R) i,factor R ε * phase (zeta R) j] := by
  rw [Choice.rotation,show Choice.sign ⟨b,false,i,j⟩ = ε from s.symm]
  congr 1
  ext k
  fin_cases k <;> rfl

variable (h : Form R ε) (a : act R 1 = action (zeta R) false 1) (i j : Group) (η : ℂ)
  (r : η ^ 3 = zeta R)
include h a r

theorem equal_rotation (w : rot R =
    diagonal ![factor R ε * phase (zeta R) i,factor R ε * phase (zeta R) i]) :
    Selected R ε := by
  obtain ⟨U,u⟩ := pairing_basis (h.reduced_units h.vac).2.1
    (h.pairing_transpose h.vac h.sign h.mass)
  obtain ⟨b,s⟩ := sign_choice h.sign
  refine select h U ⟨b,false,i,i⟩ η s (by simp [Choice.Valid]) r (unpaired_scalar a U) ?_ ?_
  · rw [w,unpaired_rotation i i η b s,diagonal_scalar,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]
  · rw [u,s]
    simp [Choice.form,Choice.sign]

theorem distinct_rotation (lt : i < j) (w : rot R =
    diagonal ![factor R ε * phase (zeta R) i,factor R ε * phase (zeta R) j]) :
    Selected R ε := by
  have ne : factor R ε * phase (zeta R) i ≠ factor R ε * phase (zeta R) j :=
    fun e => lt.ne (phase_injective h.cubic (mul_left_cancel₀ (factor_ne h) e))
  have m := h.rotation_pairing h.vac
  change rot R * cap R = cap R * (rot R)ᵀ at m
  rw [w,diagonal_transpose] at m
  have d := diagonal_of_intertwines ne m
  have u : IsUnit (cap R) := (h.reduced_units h.vac).2.1
  have s := sign_of_diagonal u (h.pairing_transpose h.vac h.sign h.mass) d
  rw [d] at u
  obtain ⟨U,⟨v,q⟩,p⟩ := diagonal_pairing_basis _ u
  refine select h U ⟨false,false,i,j⟩ η s (by simp [Choice.Valid,lt]) r (unpaired_scalar a U) ?_ ?_
  · rw [w,unpaired_rotation i j η false s,q,diagonal_mul_diagonal,diagonal_mul_diagonal]
    simp only [mul_comm]
  · rw [d,p]
    simp [Choice.form,lt.ne]

omit r in
theorem unpaired_select : Selected R ε := by
  obtain ⟨U,i,j,l,p⟩ := unpaired_turn_basis h a
  apply Selected.before U
  have t : act (rebase R U) 1 = action (zeta (rebase R U)) false 1 := by
    rw [zeta_rebase]
    exact U.isUnit.mul_left_inj.mp ((act_rebase R U 1).trans (unpaired_scalar a U))
  have w : rot (rebase R U) =
      diagonal ![factor (rebase R U) ε * phase (zeta (rebase R U)) i,
                 factor (rebase R U) ε * phase (zeta (rebase R U)) j] := by
    simp only [factor,zeta_rebase]
    exact U.isUnit.mul_left_inj.mp ((rot_rebase R U).trans p)
  obtain ⟨η,r⟩ := IsAlgClosed.exists_pow_nat_eq (zeta (rebase R U)) (show 0 < 3 by decide)
  rcases l.eq_or_lt with e|e
  · subst j
    exact equal_rotation (h.reduced U) t i η r w
  · exact distinct_rotation (h.reduced U) t i j η r e w

end CatLib.IzumiXu.Classification.Double
