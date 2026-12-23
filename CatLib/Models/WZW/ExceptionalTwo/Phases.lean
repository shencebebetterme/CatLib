/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 08:03:47 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalTwo.Dimensions
public import CatLib.Models.WZW.Fields.LabelField

/-! # The four individual fields and six twists at E₇ level two -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory DynkinType IntermediateField Finset Real
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def ScaledForm.exponent {t : DynkinType} {k d : ℕ} (A : ScaledForm t d) (a : Weight t k) :=
  ∑ i, A.position a.degree i * (a.degree i + 2)

theorem ScaledForm.casimir {t : DynkinType} {k d : ℕ} (A : ScaledForm t d) (a : Weight t k) :
    (A.exponent a : ℝ) = d * a.casimir := by
  rw [exponent,Weight.casimir_eq_sum,Int.cast_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Int.cast_mul,A.coordinate,mul_assoc,Int.cast_add,Int.cast_ofNat]
  simp only [Weight.vector,Weight.degree,Int.cast_natCast]
  rfl

namespace TypeE7.Two
local notation "V" => TypeE7.vector (k:=2) (by decide)

def fields : Fin 6 → IntermediateField ℚ ℂ :=
  ![⊥,⊥,ℚ⟮(√2 : ℂ)⟯,ℚ⟮(√5 : ℂ)⟯,ℚ⟮(√5 : ℂ)⟯,ℚ⟮(√2 : ℂ)⟯ ⊔ ℚ⟮(√5 : ℂ)⟯]

theorem individual (i : Fin 6) : (labels i).labelField = fields i := by
  have g : ℚ⟮(φ : ℂ)⟯ = ℚ⟮(√5 : ℂ)⟯ := by
    rw [goldenRatio]
    push_cast
    apply le_antisymm <;> apply adjoin_simple_le_iff.mpr
    · exact IntermediateField.div_mem _ (add_mem (one_mem _) (mem_adjoin_simple_self ℚ _))
        (by norm_num)
    have m := mem_adjoin_simple_self ℚ ((1+(√5 : ℂ))/2)
    have q := sub_mem (mul_mem (show (2:ℂ) ∈ ℚ⟮(1+(√5 : ℂ))/2⟯ by norm_num) m) (one_mem _)
    ring_nf at q ⊢
    exact q
  have o : ℚ⟮((1:ℝ) : ℂ)⟯ = ⊥ := by
    apply le_bot_iff.mp
    exact adjoin_simple_le_iff.mpr (by simp)
  unfold Weight.labelField
  fin_cases i
  · rw [qdim]; exact o
  · rw [qdim]; exact o
  · rw [qdim]; rfl
  · rw [qdim]; exact g
  · rw [qdim]; exact g
  · let := SimpleClass.fintype ℂ (W .E₇ 2)
    change ℚ⟮((labels 5).qdim : ℂ)⟯ = _
    rw [five,← (generates (k:=2) (by decide)).2,level_two.2.1]
    rfl

def expTable : Fin 6 → ℤ := ![0,120,105,112,72,57]

theorem twist (i : Fin 6) :
    (labels i).twist = Complex.exp (π * Complex.I * expTable i / 40) := by
  have a : ∀ i, form.exponent (weight i) = expTable i := by decide +kernel
  have h := form.casimir (labels i)
  rw [show form.exponent (labels i) = expTable i from a i] at h
  norm_num at h
  rw [Weight.twist,dualCoxeter_E₇,show (labels i).casimir = (expTable i : ℝ)/2 by linarith]
  push_cast
  ring_nf

end TypeE7.Two
end CatLib.WZW
