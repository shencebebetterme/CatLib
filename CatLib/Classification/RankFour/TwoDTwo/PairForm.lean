/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:39:10 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Orthogonal

/-! # Monomial normal form of the two channel pairings -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo.Matrices
open scoped Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

variable {M : Matrices} {t : ℂ}


/-- Index paired with a given index. -/
def partner (M : Matrices) (t : ℂ) (g i : Bool) : Bool :=
  if M.orthogonal t g then i else !i

def weight (M : Matrices) (t : ℂ) (g i : Bool) : ℂ :=
  if i then M.l g * t else 1

def form (M : Matrices) (t : ℂ) (g : Bool) : Block :=
  fun i j => if M.partner t g i = j then M.weight t g i else 0

theorem partner_involution (M : Matrices) (t : ℂ) (g i : Bool) :
    M.partner t g (M.partner t g i) = i := by
  unfold partner
  split <;> simp

theorem form_self (M : Matrices) (t : ℂ) (g i : Bool) :
    M.form t g i (M.partner t g i) = M.weight t g i := by simp [form]

theorem form_orthogonal {g : Bool} (a : M.orthogonal t g) : M.form t g = 1 := by
  ext i j
  simp [form,partner,weight,a,a.2,Matrix.one_apply]

theorem form_congr {N : Matrices} (sgn : N.sign = M.sign) (eta : N.η = M.η) :
    N.form t = M.form t := by
  funext g
  ext i j
  simp only [form,partner,weight,orthogonal,l,sgn,eta]
  split_ifs <;> rfl

namespace Spectral
variable (s : M.Spectral t)
include s

theorem weight_sq (g i : Bool) : M.weight t g i * M.weight t g i = 1 := by
  cases i
  · exact one_mul _
  change M.l g * t * (M.l g * t) = 1
  rw [mul_mul_mul_comm,s.laws.l_mul,s.square,one_mul]

theorem weight_ne (g i : Bool) : M.weight t g i ≠ 0 :=
  left_ne_zero_of_mul ((s.weight_sq g i).symm ▸ one_ne_zero)

theorem normal_basis (g : Bool) :
    ∃ X : Blockˣ, X.val * M.H g * (X⁻¹).val = M.H g ∧
      X.val * M.B g * (X⁻¹).val = M.B g ∧ X.val * M.P g * X.valᵀ = M.form t g := by
  by_cases a : M.orthogonal t g
  · rw [form_orthogonal a]
    exact s.orthogonal_basis g a
  let z := Units.mk0 _ (s.off_diagonal g a)
  let x : Bool → ℂˣ := fun i => if i then 1 else z⁻¹
  refine ⟨diagonalUnits x, diagonalUnits_conj _ (s.diagonalH g),
    diagonalUnits_conj _ (s.diagonalB g),?_⟩
  ext i j
  rw [diagonalUnits_congr]
  have w : M.P g false true * (z⁻¹).val = 1 := z.mul_inv
  have v : (z⁻¹).val * M.P g false true = 1 := z.inv_mul
  simp only [Units.val_inv_eq_inv_val] at w v
  cases i <;> cases j <;>
    simp [x,form,weight,partner,a,s.zero_diagonal g a,s.P_flip g false true,mul_assoc,w,v]

end Spectral

/-- A simultaneous eigenbasis normalized for both vacuum pairings, with the
sign of the crossing fixed by the first even eigenline. -/
structure Normal (M : Matrices) (t : ℂ) : Prop extends M.Spectral t where
  first : M.H false false false = 1
  pairing : ∀ g, M.P g = M.form t g

namespace Normal
variable (s : M.Normal t)
include s

theorem paired (g i : Bool) : M.P g i (M.partner t g i) ≠ 0 := by
  rw [s.pairing,M.form_self]
  exact s.weight_ne g i

theorem H_partner (g i : Bool) :
    M.H g i i = M.η * M.H g (M.partner t g i) (M.partner t g i) :=
  s.H_link _ _ _ (s.paired g i)

theorem B_partner (g i : Bool) :
    M.B g (M.partner t g i) (M.partner t g i) = M.e g * M.B g i i :=
  s.B_link _ _ _ (s.paired g i)

theorem Q_row (g i j : Bool) :
    M.B g i i * (M.weight t g i * M.Q g (M.partner t g i) j) =
      if i = j then M.l g * M.C else 0 := by
  have w := congrFun (congrFun (s.laws.BPQ g) i) j
  rw [← (s.diagonalB g).diagonal_diag,Matrix.diagonal_mul,s.pairing,
    Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply] at w
  simp only [form,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    mul_ite,mul_one,mul_zero,Matrix.diag] at w
  exact w

end Normal
end CatLib.RankFour.TwoDTwo.Matrices
