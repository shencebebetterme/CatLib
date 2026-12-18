/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:31:06 +08:00
-/
module

public import CatLib.FusionRing.NearIntegral.Codegrees
public import CatLib.Models.SlTwo.Table
public import CatLib.FusionRing.Table.BasedRing

/-! # The Ising ring retains the numerical codegree of its Perron restriction -/

@[expose] public section
noncomputable section
namespace CatLib.NearIntegral.Ising
open Finset Module
open scoped Classical
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

open BasedRingData.IsNearIntegralAt SlTwo
local notation "H" => table_laws 2
local notation "T" => FusionTable.Laws.basedRingData (table_laws 2)
local notation "R" => FusionTable.Laws.regularAlgebra (table_laws 2)

theorem near : (T).IsNearIntegralAt 1 where
  nonunit := by
    change (H).basis 1 ≠ 1
    rw [← (H).basis_unit]
    exact (H).basis.injective.ne (by decide)
  selfDual := rfl
  closed := by
    intro i j hi hj
    rw [(H).basedRingData_coeff]
    fin_cases i <;> fin_cases j <;> first | contradiction | decide

theorem unit : (T).IsUnital := (H).basedRingData_isFusion.2

def sign : Fin 3 → ℤ := ![1,0,-1]

def signCharacter : (R) →+* ℤ where
  __ := ((H).basis.constr ℤ sign).toAddMonoidHom
  map_one' := by
    rw [← (H).basis_unit]
    change (H).basis.constr ℤ sign ((H).basis 0) = 1
    rw [Module.Basis.constr_basis]
    rfl
  map_mul' := by
    apply (T).map_mul_of_basis
    intro i j
    let f := (H).basis.constr ℤ sign
    change f ((H).basis i * (H).basis j) = f ((H).basis i) * f ((H).basis j)
    rw [(H).basis_mul]
    simp only [f,map_sum,map_zsmul,Module.Basis.constr_basis]
    fin_cases i <;> fin_cases j <;> decide

theorem sign_basis (i : Fin 3) : signCharacter ((T).basis i) = sign i :=
  (H).basis.constr_basis ℤ sign i

theorem mass : (T).nearMass 1 = 2 := by
  have a := near.integral_left unit (by decide : (0 : Fin 3) ≠ 1)
  have c := near.integral_left unit (by decide : (2 : Fin 3) ≠ 1)
  rw [(H).basedRingData_coeff] at a c
  have e : @Finset.erase (Fin (2+1)) (fun a b => Classical.propDecidable (a = b)) univ 1 = {0,2} := by
    ext i
    simp only [mem_erase,mem_univ,and_true,mem_insert,mem_singleton]
    fin_cases i <;> decide
  rw [BasedRingData.nearMass,e,sum_pair (by decide : (0 : Fin (2+1)) ≠ 2)]
  have f : table 2 0 1 1 = 1 := by decide
  have g : table 2 2 1 1 = 1 := by decide
  simp only [f,g,Nat.cast_one,Int.cast_one] at a c
  change 1 = (T).fpDim ((T).basis 0) at a
  change 1 = (T).fpDim ((T).basis 2) at c
  rw [← a,← c]
  norm_num

theorem occurs_two : Occurs (T) 2 := by
  let χ := (Int.castRingHom ℂ).comp signCharacter
  have s (i : Fin 3) : χ ((T).basis i) = (sign i : ℂ) := by simp [χ,sign_basis]
  have value := occurs_line (B := T) χ
  have dual (i : Fin 3) : (T).dual i = i := rfl
  norm_num [Fin.sum_univ_succ,dual,s,sign] at value
  exact value

/-- Removing every value equal to N in Corollary 3.5 loses a codegree.
Here N = 2 occurs and neither of the two exceptional characters supplies it. -/
theorem retained :
    Occurs (T) ((T).nearMass 1 : ℂ) ∧
    (T).fpDim ((T).basis 1) ≠ 0 ∧ near.negativeCharacter unit ((T).basis 1) ≠ 0 := by
  refine ⟨by rw [mass]; norm_num; exact occurs_two,
    ((T).fpDim_basis_pos unit ((T).isTransitive_of_unital unit) 1).ne',?_⟩
  intro e
  have t := near.negativeCharacter_negative unit
  rw [e] at t
  exact lt_irrefl _ t


theorem inherited_mass :
    near.Inherited unit ((T).nearMass 1 : ℂ) ∧
    (T).nearMass 1 + ((T).fpDim ((T).basis 1) : ℂ) ^ 2 ≠ ((T).nearMass 1 : ℂ) ∧
    (T).nearMass 1 + near.negativeCharacter unit ((T).basis 1) ^ 2 ≠ ((T).nearMass 1 : ℂ) := by
  obtain ⟨p,u,v⟩ := retained
  have a := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr u)
  have c := pow_ne_zero 2 v
  have ne (x y : ℂ) (hy : y ≠ 0) : x + y ≠ x := fun e => hy (add_left_cancel (e.trans (add_zero x).symm))
  exact ⟨((near.codegrees unit _).mp p).resolve_right
    (by rintro (e|e); exact ne _ _ a e.symm; exact ne _ _ c e.symm),ne _ _ a,ne _ _ c⟩

end CatLib.NearIntegral.Ising
