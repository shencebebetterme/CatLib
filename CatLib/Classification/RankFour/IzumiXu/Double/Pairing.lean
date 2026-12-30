/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:53:04 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Double.DiagonalAction
public import CatLib.LinearAlgebra.Matrix.PairingBasis

/-! # Canonical pairings in a two-dimensional character space -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification.Double
open FusionMultiplicity Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Standard matrix of the pairing in a pair of isotropic lines. -/
def hyperbolic (ε : ℂ) : Mat := !![0,1; ε,0]

theorem diagonal_of_intertwines {a b : ℂ} (ne : a ≠ b) {X : Mat}
    (h : diagonal ![a,b] * X = X * diagonal ![a,b]) :
    X = diagonal ![X 0 0,X 1 1] := by
  have f : (a-b) * X 0 1 = 0 := by
    have w := congrFun (congrFun h 0) 1
    rw [diagonal_mul,mul_diagonal] at w
    change a * X 0 1 = X 0 1 * b at w
    linear_combination w
  have g : (a-b) * X 1 0 = 0 := by
    have w := congrFun (congrFun h 1) 0
    rw [diagonal_mul,mul_diagonal] at w
    change b * X 1 0 = X 1 0 * a at w
    linear_combination -w
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact (mul_eq_zero.mp f).resolve_left (sub_ne_zero.mpr ne)
  · exact (mul_eq_zero.mp g).resolve_left (sub_ne_zero.mpr ne)
  · rfl

theorem scale_hyperbolic {W : Mat} {ε : ℂ}
    (u : IsUnit W) (t : Wᵀ = ε • W) (a : W 0 0 = 0) (b : W 1 1 = 0) :
    ∃ U : Matˣ, (∃ v : Copy → ℂ, U.val = diagonal v) ∧
      U.val * (W * U.valᵀ) = hyperbolic ε := by
  have q : W 0 1 ≠ 0 := by
    intro e
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,det_fin_two] at u
    simp [a,e] at u
  have e : W 1 0 = ε * W 0 1 := congrFun (congrFun t 0) 1
  let v := ![(W 0 1)⁻¹,(1:ℂ)]
  have p : IsUnit (diagonal v) := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,det_diagonal,Fin.prod_univ_two]
    exact mul_ne_zero (inv_ne_zero q) one_ne_zero
  refine ⟨p.unit,⟨v,rfl⟩,?_⟩
  change diagonal v * (W * (diagonal v)ᵀ) = _
  rw [diagonal_transpose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [v,hyperbolic,mul_diagonal,diagonal_mul,a,b,e,q]

private def isotropic : Mat := !![1,Complex.I;1/2,-Complex.I/2]

private theorem isotropic_identity : isotropic * isotropicᵀ = hyperbolic 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [isotropic,hyperbolic,Matrix.mul_apply,Fin.sum_univ_two] <;>
    ring_nf <;> norm_num [Complex.I_sq]

private theorem isotropic_unit : IsUnit isotropic := by
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,det_fin_two]
  simp [isotropic]
  intro e
  exact Complex.I_ne_zero (by linear_combination -e)

theorem pairing_basis {W : Mat} {ε : ℂ} (u : IsUnit W) (t : Wᵀ = ε • W) :
    ∃ U : Matˣ, U.val * (W * U.valᵀ) = hyperbolic ε := by
  by_cases p : ε = 1
  · subst ε
    rw [one_smul] at t
    obtain ⟨A,a⟩ := symmetric_pairing_basis (by norm_num) u t
    refine ⟨isotropic_unit.unit * A,?_⟩
    change isotropic * A.val * (W * (isotropic * A.val)ᵀ) = _
    rw [transpose_mul,mul_assoc,← mul_assoc W,← mul_assoc A.val,a,one_mul,isotropic_identity]
  have z (i : Copy) : W i i = 0 := by
    have q : W i i = ε * W i i := congrFun (congrFun t i) i
    exact (mul_eq_zero.mp (show (1-ε) * W i i = 0 by rw [sub_mul,one_mul,← q,sub_self])).resolve_left
      (sub_ne_zero.mpr (Ne.symm p))
  obtain ⟨U,_,w⟩ := scale_hyperbolic u t (z 0) (z 1)
  exact ⟨U,w⟩

theorem sign_of_diagonal {W : Mat} {ε : ℂ} (u : IsUnit W) (t : Wᵀ = ε • W)
    (w : W = diagonal ![W 0 0,W 1 1]) : ε = 1 := by
  have v : W 0 0 ≠ 0 := by
    intro e
    rw [w,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,det_diagonal,Fin.prod_univ_two] at u
    simp [e] at u
  apply mul_right_cancel₀ v
  rw [one_mul]
  exact (congrFun (congrFun t 0) 0).symm

end CatLib.IzumiXu.Classification.Double
