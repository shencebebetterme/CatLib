/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:07:52 +08:00
-/
module

public import CatLib.Models.WZW.Fields.RealCyclotomic
public import CatLib.Models.WZW.Fields.Dimension

/-! # Integral matrices for the basic form and character phases -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
variable {t : DynkinType} {d k : ℕ}
local notation "I" => Fin t.rank
local notation "L" => Fin t.rank → ℤ
local notation "κ" => t.shiftedLevel k

/-- The inverse Gram matrix in the coroot basis, scaled by a positive integer. -/
structure ScaledForm (t : DynkinType) (d : ℕ) where
  pos : 0 < d
  entry : Fin t.rank → Fin t.rank → ℤ
  check : ∀ i l, ∑ j, entry i j * ((t.corootScale j : ℤ) * t.cartan j l) =
    if l = i then (d : ℤ) else 0

namespace ScaledForm
variable (A : ScaledForm t d)

def position (x : L) (i : I) : ℤ := ∑ j, A.entry i j * x j

theorem coordinate (x : L) (i : I) :
    (A.position x i : ℝ) = d * ((t.dynkinCoordinates.symm x).val i) := by
  let y := t.dynkinCoordinates.symm x
  have h (j : I) : (x j : ℝ) = ∑ l, y.val l * (t.corootScale j * (t.cartan j l : ℝ)) := by
    have e := t.dynkinCoordinates_apply y j
    rw [show t.dynkinCoordinates y = x from Equiv.apply_symm_apply _ _,t.levelForm.symmetric.eq] at e
    rw [e]
    conv_lhs => rw [pi_eq_sum_univ' y.val]
    rw [map_sum]
    apply sum_congr rfl
    intro l _
    rw [map_smul,smul_eq_mul,t.levelForm_entry]
  rw [position,Int.cast_sum]
  simp only [Int.cast_mul,h,Finset.mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ l, y.val l * ((∑ j, A.entry i j * ((t.corootScale j : ℤ) * t.cartan j l) : ℤ) : ℝ) := by
      simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,Finset.mul_sum]
      refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by
      simp only [A.check,Int.cast_ite,Int.cast_natCast,Int.cast_zero,mul_ite,mul_zero,
        sum_ite_eq',mem_univ,ite_true]
      exact mul_comm _ _

theorem pairing (x y : L) :
    ((∑ i, A.position x i * y i : ℤ) : ℝ) =
      d * t.levelForm.form (t.dynkinCoordinates.symm x) (t.dynkinCoordinates.symm y) := by
  let a := t.dynkinCoordinates.symm x
  let b := t.dynkinCoordinates.symm y
  change _ = d * t.levelForm.form a.val b.val
  rw [t.levelForm.symmetric.eq,pi_eq_sum_univ' a.val,map_sum,mul_sum,Int.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,← t.dynkinCoordinates_apply,show t.dynkinCoordinates b = y from
    Equiv.apply_symm_apply _ _,Int.cast_mul,A.coordinate,mul_assoc]

theorem phase (b : Weight t k) (y : L) :
    t.phase k b (t.dynkinCoordinates.symm y) =
      zeta (d*κ) ^ (∑ i, A.position (fun j => (b.val j : ℤ)+1) i * y i) := by
  let x := fun j => (b.val j : ℤ)+1
  let p := t.levelForm.form (t.dynkinCoordinates.symm x) (t.dynkinCoordinates.symm y)
  change Complex.exp ((p / κ : ℝ) * (2 * (Real.pi : ℂ) * Complex.I)) =
    zeta (d*κ) ^ (∑ i, A.position x i * y i)
  rw [zeta,← Complex.exp_int_mul]
  congr 1
  have e := congrArg Complex.ofReal (A.pairing x y)
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_intCast] at e
  rw [e,Complex.ofReal_div,Complex.ofReal_natCast,Nat.cast_mul]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr A.pos.ne'
  dsimp only [p]
  field_simp

include A in
theorem upper : eigenvalueField t k ≤ cyclotomic (d*κ) := by
  refine (eigenvalueField_le_iff _).mpr fun a b => ?_
  rw [← a.actualCharacter_eq b (t.characters a),Weight.actualCharacter]
  exact IntermediateField.sum_mem _ fun i _ => by
    rw [A.phase]
    exact IntermediateField.pow_mem _ (mem_adjoin_simple_self ℚ _) _

end ScaledForm
end CatLib.WZW
