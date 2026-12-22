/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 13:35:35 +08:00
-/
module

public import CatLib.Models.SlTwo.Fields.Fields
public import CatLib.Modular.VerlindeField

/-! # The A₁ row of the dimension and Verlinde field tables -/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open CategoryTheory MonoidalCategory IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {k : ℕ}


open FusionCenter CatLib.SlTwo.Field
namespace SU2
variable (k)
local notation "R" => RibbonCategory.ribbon (C := SU2 k)
local notation "B" => fusionBasedRingData (C := SU2 k) ℂ

theorem verlinde (h : 1 ≤ k) : verlindeField (R) = realField (2*(k+2)) := by
  have e (a b : Weight k) :
      (R).sMatrix ℂ (labels k a) (labels k b) = (sMatrix k a b : ℂ) :=
    congrFun (congrFun (sMatrix_eq k) a) b
  apply le_antisymm
  · apply (verlindeField_le_iff _ _).mpr
    intro i j
    obtain ⟨a,rfl⟩ := (labels k).surjective i
    obtain ⟨b,rfl⟩ := (labels k).surjective j
    rw [e]
    exact matrix_mem a b
  · apply (first_iff _ h).mp
    rw [← sMatrix_zero_left,← e]
    exact sMatrix_mem_verlindeField _ _ _

theorem odd_level (h : Odd k) : realField (2*(k+2)) = realField (k+2) := by
  have p := Nat.odd_iff.mp h
  have hk : 1 ≤ k := by omega
  by_cases l : k=1
  · subst k
    unfold realField
    rw [show 2*(1+2) = (6 : ℕ) by decide, show 1+2=(3 : ℕ) by decide]
    simp only [Nat.cast_ofNat]
    rw [show 2*Real.pi/6 = Real.pi/3 by ring,Real.cos_pi_div_three,
      show 2*Real.pi/3 = Real.pi-Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
    apply le_antisymm <;> apply adjoin_simple_le_iff.mpr <;> push_cast <;> norm_num <;>
      exact IntermediateField.div_mem _ (by norm_num) (by norm_num)
  let a : Weight k := ⟨1,by omega⟩
  have eq : qdim k a.rev = qdim k a := by
    rw [← sMatrix_zero_right, sMatrix_reflect]
    simp
  have t := interior a.rev (by simp [a,Fin.val_rev]; omega) (by simp [a,Fin.val_rev]; omega)
  rw [ite_eq_left (show Even a.rev.val by rw [Nat.even_iff]; simp [a,Fin.val_rev]; omega),eq] at t
  rw [← t,interior a (by simp [a]) (by simp [a]; omega)]
  simp [a]

variable [Fintype (SimpleClass (SU2 k))]

theorem simple_field (h : 1 ≤ k) : (B).simpleFPField = realField (2*(k+2)) := by
  have e (i : Weight k) : (B).fpDim ((B).basis (labels k i)) = qdim k i := by
    have t := (data k).fpDim i
    rw [fusionFPDim_eq_basedRing,fusionObjectClass_rep] at t
    exact t
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨a,rfl⟩ := (labels k).surjective i
    change ((B).fpDim ((B).basis (labels k a)) : ℂ) ∈ realField (2*(k+2))
    rw [e,← sMatrix_zero_left]
    exact matrix_mem _ _
  · apply (first_iff _ h).mp
    rw [← e]
    exact (B).mem_simpleFPField _

theorem global_field : (B).globalFPField = realField (k+2) := by
  have t := Field.global k
  rw [fusionGlobalFPDim_eq_basedRing] at t
  exact t

/-- Figure 1 and Proposition 4.7 for the rank-one Lie algebra. -/
theorem fields (h : 1 ≤ k) :
    (B).globalFPField = realField (k+2) ∧
    (B).simpleFPField = (if Even k then realField (2*(k+2)) else realField (k+2)) ∧
    verlindeField (R) = (B).simpleFPField := by
  rw [simple_field k h,verlinde k h]
  refine ⟨global_field k,?_,rfl⟩
  split
  · rfl
  · exact odd_level k (Nat.not_even_iff_odd.mp ‹_›)

end SU2
end CatLib.SlTwo
