/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 16:51:32 +08:00
-/
module

public import CatLib.Models.WZW.Fields.Intermediate
public import CatLib.Models.WZW.Fields.GlobalTable
public import CatLib.Models.WZW.Fields.TypeDSimple
public import CatLib.Models.WZW.Fields.TypeBFields

/-! # The interval between the global and simple dimension fields in every type -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

open SlTwo (realField)
variable {t : DynkinType} {k : ℕ}
local notation "BData" => fusionBasedRingData (C := W t k) ℂ
variable [Fintype (SimpleClass (W t k))]

theorem simple_algebraic : (BData).simpleFPField ≤ algebraicClosure ℚ ℂ :=
  field_bounds.2.1.trans (real_algebraic (Nat.mul_pos (by decide)
    (Nat.mul_pos t.lacing_pos (t.shiftedLevel_pos k))))

theorem no_middle_of_generator (a : Weight t k)
    (h : (BData).simpleFPField = ℚ⟮(a.qdim : ℂ)⟯) :
    NoMiddle (BData).globalFPField (BData).simpleFPField :=
  NoMiddle.simple simple_algebraic ((global_le_iff _).mp le_rfl a) h.le

open Real in
theorem no_middle_of_sqrt (n : ℕ)
    (h : (BData).simpleFPField = ℚ⟮(√(n:ℝ) : ℂ)⟯) :
    NoMiddle (BData).globalFPField (BData).simpleFPField := by
  refine NoMiddle.simple simple_algebraic (x := (√(n:ℝ) : ℂ)) ?_ h.le
  rw [← Complex.ofReal_pow,sq_sqrt (by positivity),Complex.ofReal_natCast]
  exact IntermediateField.natCast_mem _ _

theorem no_middle (hk : 1 ≤ k) : NoMiddle (BData).globalFPField (BData).simpleFPField := by
  cases t with
  | A n hn => exact no_middle_of_generator _ (TypeA.vector_field hn hk)
  | B n hn =>
    by_cases h : 3 ≤ k
    · rw [TypeB.global_field hn h,(TypeB.fields hn h).1]
      split
      · exact NoMiddle.refl _
      rw [show 4 = 2*2 from rfl,mul_assoc]
      exact NoMiddle.double _ (Nat.mul_pos (by decide) (shiftedLevel_pos _ _))
    rcases (by omega : k = 1 ∨ k = 2) with rfl|rfl
    · exact no_middle_of_sqrt 2 (by rw [(TypeB.level_one hn).2,Nat.cast_ofNat])
    exact no_middle_of_sqrt (2*n+1) (by rw [(TypeB.level_two hn).2]; push_cast; rfl)
  | C n hn =>
    by_cases one : k = 1
    · subst k
      rw [TypeC.level_one hn,TypeC.simple_field hn le_rfl,shiftedLevel,dualCoxeter_C,
        show 1+(n+1) = n+2 by omega]
      exact NoMiddle.double _ (by omega)
    by_cases h : n = 2 ∧ k = 2
    · obtain ⟨rfl,rfl⟩ := h
      exact no_middle_of_sqrt 5 (by rw [TypeC.two_two.2.1,TypeE6.ten,Nat.cast_ofNat])
    rw [TypeC.simple_field hn hk,TypeC.global_field hn (by omega) (by omega)]
    exact NoMiddle.refl _
  | D n hn =>
    by_cases h : 3 ≤ k
    · rw [TypeD.global_field hn h,TypeD.simple_field hn h]
      split
      · exact NoMiddle.double _ (shiftedLevel_pos _ _)
      exact NoMiddle.refl _
    rcases (by omega : k = 1 ∨ k = 2) with rfl|rfl
    · exact NoMiddle.of_le ((TypeD.level_one hn).2.le.trans bot_le)
    exact no_middle_of_sqrt n (TypeD.level_two hn).2
  | E₆ => exact no_middle_of_generator _ (TypeE6.simple_generator hk)
  | E₇ => exact no_middle_of_generator _ (TypeE7.generates hk).2
  | E₈ =>
    by_cases h : 2 ≤ k
    · exact no_middle_of_generator _ (TypeE8.generates h)
    obtain rfl : k = 1 := by omega
    exact NoMiddle.of_le (TypeE8.level_one.2.1.le.trans bot_le)
  | F₄ => exact NoMiddle.of_le (TypeF.generates hk).2.le
  | G₂ => exact NoMiddle.of_le (TypeG.generates hk).2.le

def Weight.labelField (a : Weight t k) := ℚ⟮(a.qdim : ℂ)⟯

theorem Weight.labelField_le (a : Weight t k) : a.labelField ≤ (BData).simpleFPField :=
  adjoin_simple_le_iff.mpr ((simple_le_iff _).mp le_rfl a)

theorem Weight.labelField_eq (hk : 1 ≤ k) (a : Weight t k)
    (h : (BData).globalFPField ≤ a.labelField) :
    a.labelField = (BData).globalFPField ∨ a.labelField = (BData).simpleFPField :=
  no_middle hk _ h a.labelField_le

theorem Weight.labelField_of_rational (hk : 1 ≤ k) (a : Weight t k)
    (h : (BData).globalFPField = ⊥) :
    a.labelField = ⊥ ∨ a.labelField = (BData).simpleFPField := by
  simpa only [h] using a.labelField_eq hk (h.le.trans bot_le)

end CatLib.WZW
