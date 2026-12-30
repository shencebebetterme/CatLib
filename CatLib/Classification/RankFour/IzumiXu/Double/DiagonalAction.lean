/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:50:25 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Double.Shape
public import CatLib.LinearAlgebra.Matrix.Periodic

/-! # The two possible residual actions -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification.Double
open FusionMultiplicity Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Charges of the residual action on the two copies. The determinant
forces either two trivial characters or a dual pair. -/
def charge (paired : Bool) (d : Copy) : Group :=
  if paired then if d = 0 then 1 else 2 else 0

def exponent (paired : Bool) (g : Group) (d : Copy) : Group :=
  -(g*g) + g * charge paired d

def action (z : ℂ) (paired : Bool) (g : Group) : Mat :=
  diagonal (fun d => phase z (exponent paired g d))

theorem action_one (z : ℂ) (paired : Bool) :
    action z paired 1 = if paired then diagonal ![(1:ℂ),z] else z ^ 2 • (1:Mat) := by
  cases paired <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    first | rfl | simp [action]
  all_goals rfl

theorem action_two (z : ℂ) (paired : Bool) :
    action z paired 2 = if paired then diagonal ![z,(1:ℂ)] else z ^ 2 • (1:Mat) := by
  cases paired <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    first | rfl | simp [action]
  all_goals rfl

def swap : Mat := !![0,1;1,0]

theorem swap_mul : swap * swap = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swap,Matrix.mul_apply,Fin.sum_univ_two]

def swapUnit : Matˣ := ⟨swap,swap,swap_mul,swap_mul⟩

theorem swap_diagonal (a b : ℂ) :
    swap * diagonal ![a,b] = diagonal ![b,a] * swap := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swap,mul_diagonal,diagonal_mul]

theorem two_eq (f : Copy → ℂ) (a b : ℂ) (u : f 0 = a) (v : f 1 = b) :
    f = ![a,b] := by
  funext i
  fin_cases i
  · exact u
  · exact v

private theorem classify_diagonal {z : ℂ} (c : Cubic z) (f : Copy → ℂ)
    (rf : f 0 ^ 3 = 1) (m : f 0 * f 1 = z) :
    ∃ (U : Matˣ) (paired : Bool), U.val * diagonal f = action z paired 1 * U.val := by
  rcases c.roots rf with u|u|u
  · have v : f 1 = z := by simpa only [u,one_mul] using m
    refine ⟨1,true,?_⟩
    simp [two_eq f 1 z u v,action_one]
  · have v : f 1 = 1 := mul_left_cancel₀ c.ne_zero (by rw [← u,m,mul_one,u])
    refine ⟨swapUnit,true,?_⟩
    rw [two_eq f z 1 u v,action_one,ite_eq_left rfl]
    exact swap_diagonal z 1
  · have v : f 1 = z ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 c.ne_zero)
      rw [show z ^ 2 * f 1 = z by rw [← u,m],← pow_add,show 2+2=3+1 from rfl,pow_succ,
        c.cube,one_mul]
    refine ⟨1,false,?_⟩
    simp only [Units.val_one,one_mul,mul_one,action_one,ite_false,Bool.false_eq_true]
    rw [two_eq f _ _ u v]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

variable {R : Data} {ε : ℂ} (h : Form R ε)
include h

theorem diagonal_action : ∃ (U : Matˣ) (paired : Bool),
    act (rebase R U) 1 = action (zeta R) paired 1 := by
  obtain ⟨V,f,t,e⟩ := periodic_matrix_basis (act R 1) (act_cube h)
  have d := congrArg Matrix.det e
  rw [det_mul,det_mul,mul_comm,act_det h,det_diagonal,Fin.prod_univ_two] at d
  have p : f 0 * f 1 = zeta R := mul_right_cancel₀
    ((Matrix.isUnit_iff_isUnit_det _).mp V.isUnit).ne_zero d.symm
  obtain ⟨U,c,q⟩ := classify_diagonal h.cubic f (t 0) p
  refine ⟨U * V,c,?_⟩
  apply (U*V).isUnit.mul_left_inj.mp
  rw [act_rebase,Units.val_mul,Matrix.mul_assoc,e,← Matrix.mul_assoc,q,Matrix.mul_assoc]

theorem act_formula {paired : Bool} (a : act R 1 = action (zeta R) paired 1) (g : Group) :
    act R g = action (zeta R) paired g := by
  have c : zeta R ^ 3 = 1 := h.cubic.cube
  have q : zeta R ^ 2 * zeta R ^ 2 = zeta R := by rw [← pow_add,show 2+2=3+1 by decide,pow_succ,c,one_mul]
  fin_cases g
  · change act R 0 = _
    rw [show act R 0 = 1 from S.phaseAction_zero]
    ext i j
    simp [action,exponent,show phase (zeta R) 0 = 1 by rfl]
  · exact a
  · change act R 2 = action _ _ 2
    rw [act_sq h,a,action_one,action_two]
    cases paired
    · simp only [Bool.false_eq_true,ite_false,smul_pow,one_pow,smul_smul]
      rw [pow_two (zeta R ^ 2),q,← pow_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_two]
      linear_combination c

end CatLib.IzumiXu.Classification.Double
