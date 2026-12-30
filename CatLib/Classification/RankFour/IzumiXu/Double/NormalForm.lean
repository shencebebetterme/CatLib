/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:55:02 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Double.Coordinates

/-! # Diagonalizing the reduced rotation -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification.Double
open FusionMultiplicity Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem root_label {z a : ℂ} (c : Cubic z) (q : a ^ 3 = 1) :
    ∃ i : Group, phase z i = a := by
  rcases c.roots q with e|e|e
  · exact ⟨0,e.symm⟩
  · exact ⟨1,e.symm⟩
  · exact ⟨2,e.symm⟩

theorem phase_injective {z : ℂ} (c : Cubic z) : Function.Injective (phase z) := by
  have q : z^2 ≠ 1 := fun e => c.ne_one (by
    have h := c.cube
    rwa [pow_succ,e,one_mul] at h)
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact (q h).elim | exact (q h.symm).elim |
      exact (c.ne_one h).elim | exact (c.ne_one h.symm).elim |
      exact (c.sq_ne h).elim | exact (c.sq_ne h.symm).elim

theorem diagonal_scalar (a : ℂ) : diagonal ![a,a] = a • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem sign_choice {ε : ℂ} (e : ε ^ 2 = 1) : ∃ b : Bool, ε = if b then -1 else 1 := by
  rcases sq_eq_one_iff.mp e with rfl|rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

variable {R : Data} {ε : ℂ} (h : Form R ε)
include h

def factor (R : Data) (ε : ℂ) := ε * base (zeta R)

theorem factor_ne : factor R ε ≠ 0 :=
  mul_ne_zero (by intro e; have u := h.sign; rw [e] at u; norm_num at u) (base_ne h.cubic)

theorem rot_scaled_cube {p : Bool} (a : act R 1 = action (zeta R) p 1) :
    ((factor R ε)⁻¹ • rot R) ^ 3 = (if p then zeta R else 1) • (1 : Mat) := by
  have e : ε ^ 3 = ε := by rw [pow_succ,h.sign,one_mul]
  have v : factor R ε ^ 3 = ε * base (zeta R) ^ 3 := by rw [factor,mul_pow,e]
  rw [smul_pow,rot_cube h a,← v,inv_pow,smul_smul,← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (factor_ne h)),one_mul]

theorem unpaired_turn_basis (a : act R 1 = action (zeta R) false 1) :
    ∃ (U : Matˣ) (i j : Group), i ≤ j ∧
      U.val * rot R = diagonal ![factor R ε * phase (zeta R) i,
        factor R ε * phase (zeta R) j] * U.val := by
  have w : ((factor R ε)⁻¹ • rot R) ^ 3 = 1 := by rw [rot_scaled_cube h a]; simp
  obtain ⟨U,u,q,t⟩ := periodic_matrix_basis _ w
  obtain ⟨i,f⟩ := root_label h.cubic (q 0)
  obtain ⟨j,g⟩ := root_label h.cubic (q 1)

  let x := factor R ε * phase (zeta R) i
  let y := factor R ε * phase (zeta R) j
  have v : factor R ε • diagonal u = diagonal ![x,y] := by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [x,y,f,g]
  have p : U.val * rot R = diagonal ![x,y] * U.val := by
    rw [← v,Matrix.smul_mul,← t,Matrix.mul_smul,smul_inv_smul₀ (factor_ne h)]
  rcases le_total i j with e|e
  · exact ⟨U,i,j,e,p⟩
  · refine ⟨swapUnit * U,j,i,e,?_⟩
    change swap * U.val * rot R = diagonal ![y,x] * (swap * U.val)
    rw [mul_assoc,p,← mul_assoc,swap_diagonal,mul_assoc]

end CatLib.IzumiXu.Classification.Double
