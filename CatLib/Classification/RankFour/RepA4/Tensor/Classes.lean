/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:45:16 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Tensor.Forget
public import CatLib.Classification.RankFour.RepA4.Tensor.Separation

/-! # The two unmarked tensor classes of the A₄ rule

The trace of a self-pairing, divided by the dimension of the triplet,
is a complete invariant. Its sign determines whether a braiding exists.
Both braided realizations forget to the positive tensor class.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory FusionTable TensorCategory LowRankPointed
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

local instance : NeZero (Nat.card (alternatingGroup (Fin 4)) : ℂ) :=
  ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = RankFour.Model.repA4.table)

include h in
theorem braidable_iff : Nonempty (BraidedCategory C) ↔ IsTensorEquivalent ℂ C Ordinary := by
  constructor
  · rintro ⟨b⟩
    exact tensor_of_braided h
  intro t
  obtain ⟨E,m,_⟩ := (isTensorEquivalent_iff ℂ _ _).mp t
  exact ⟨BraidedCategory.ofFullyFaithful E.functor⟩

theorem Triality.braidable_iff (i : ZMod 2) :
    Nonempty (BraidedCategory (Triality.Model i)) ↔ i = 0 :=
  (RepA4.braidable_iff (Triality.table i)).trans
    ((show IsTensorEquivalent ℂ (Triality.Model i) Ordinary ↔
        IsTensorEquivalent ℂ (Triality.Model i) (Triality.Model 0) from
      ⟨fun t => t.trans zero_ordinary.symm,fun t => t.trans zero_ordinary⟩).trans
      (Triality.tensor_iff i 0))

theorem braidable_iff_loop : Nonempty (BraidedCategory C) ↔ loop h = 3 := by
  have v : loop (Triality.table 0) = 3 := (Triality.loop_value 0).trans (by simp [root_zero])
  rw [braidable_iff h,← v,← tensor_iff h (Triality.table 0)]
  exact ⟨fun t => t.trans zero_ordinary.symm,fun t => t.trans zero_ordinary⟩

abbrev TensorModel := Realization.{1,0,0} ℂ laws
abbrev tensorRel : Setoid TensorModel := Realization.tensorSetoid ℂ _

def tensorRealization (i : ZMod 2) : TensorModel :=
  Realization.ofTable ℂ laws (Triality.Model i) (Triality.labels i) (Triality.table i)

def tensorInvariant (P : TensorModel) : ℂ := loop P.table_eq / 3

theorem tensorInvariant_model (i : ZMod 2) :
    tensorInvariant (tensorRealization i) = root i := by
  change loop (Triality.table i) / 3 = _
  rw [Triality.loop_value, mul_div_cancel_left₀ _ (by norm_num : (3:ℂ) ≠ 0)]

theorem tensorInvariant_forget (P : BraidedModel) :
    tensorInvariant P.toRealization = 1 := by
  have eq := (braidable_iff_loop P.table_eq).mp ⟨P.braiding⟩
  exact (congrArg (fun z : ℂ => z / 3) eq).trans (div_self (by norm_num : (3:ℂ) ≠ 0))

theorem tensor_classification :
    ClassifiedBy tensorRel tensorInvariant (fun z => z ^ 2 = 1) where
  exists_iff z := by
    constructor
    · intro hz
      let u := Units.mk0 z (by intro f; rw [f] at hz; norm_num at hz)
      have hu : u ^ 2 = 1 := Units.ext ((Units.val_pow_eq_pow_val u 2).trans hz)
      obtain ⟨i,p⟩ := exists_root u hu
      exact ⟨tensorRealization i,(tensorInvariant_model i).trans (congrArg Units.val p)⟩
    rintro ⟨P,rfl⟩
    obtain ⟨i,t⟩ := Triality.cover P.table_eq
    have p : tensorInvariant P = root i :=
      (congrArg (fun z : ℂ => z / 3) (loop_eq P.table_eq (Triality.table i) t)).trans
        (tensorInvariant_model i)
    rw [p,← Units.val_pow_eq_pow_val,← root_nsmul,
      (show ∀ j : ZMod 2, 2 • j = 0 by decide +kernel),root_zero]
    rfl
  equiv_iff P Q := (Realization.tensorSetoid_iff P Q).trans
    ((tensor_iff P.table_eq Q.table_eq).trans (div_left_inj' (by norm_num : (3:ℂ) ≠ 0)).symm)

theorem card_tensor : Nat.card (Quotient tensorRel) = 2 := by
  rw [Nat.card_congr tensor_classification.classesEquiv,Nat.card_congr signs.symm,
    Nat.card_eq_fintype_card,Fintype.card_bool]

end CatLib.RankFour.RepA4
