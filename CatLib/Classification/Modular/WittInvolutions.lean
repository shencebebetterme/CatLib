/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:47:41 +08:00
-/
module

public import CatLib.Classification.Modular.WittRanks
public import CatLib.Classification.Modular.WittComparison

/-! # The four Witt classes fixed by orientation reversal

Reversal acts on each rank separately. Across the range of the
classification the fixed classes are the vacuum, the three-fermion
plane and the two anisotropic lines of order five.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory LowRankModular LowRankPointed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace RibbonStructure.IsModular
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {r : RibbonStructure C} (m : r.IsModular ℂ)

/-- Without any minimality assumption, the only nonzero classes fixed by
reversal are represented by the three pointed involutions themselves. -/
theorem wittClass_self_inverse_iff (hi : Nat.card (SimpleClass C) ≤ 5) :
    m.wittClass = -m.wittClass ↔ m.wittClass = 0 ∨
      ∃ x : LowRankPointed.Involution, Nonempty (LinearBraidedEquivalence ℂ x.val.Model C) := by
  constructor
  · intro eq
    rcases m.witt_reductions hi with ⟨lo,a⟩|z|⟨e,h⟩
    · exact .inr ((m.self_inverse_iff lo hi a).mp eq)
    · exact .inl z
    rw [SlTwo.LevelFour.wittClass_eq e h m] at eq
    exact (Three.value_ne_neg _ eq).elim
  · rintro (z|⟨x,⟨E⟩⟩)
    · rw [z,neg_zero]
    exact (m.self_inverse_iff
      (by rw [← Nat.card_congr (SimpleClass.equivOfEquivalence E.equiv),x.val.rank_model]
          exact (rank_bounds x.val).1)
      hi (E.completelyAnisotropic_iff.mp x.anisotropic)).mpr ⟨x,⟨E⟩⟩

end RibbonStructure.IsModular

namespace LowRankPointed.Involution

theorem value_ne_zero (x : LowRankPointed.Involution) : x.value ≠ 0 := by
  let m := x.val.positive.modular
  have t := m.nondegenerateModel.wittClass_eq_zero_iff_rank_one x.anisotropic
  rw [m.nondegenerateModel.wittClass_eq (M := x.val.wittModel) LinearBraidedEquivalence.refl,
    x.val.rank_model] at t
  have lo := (rank_bounds x.val).1
  exact fun z => (show x.val.rank ≠ 1 by omega) (t.mp z)

theorem order (x : LowRankPointed.Involution) : addOrderOf x.value = 2 :=
  addOrderOf_eq_prime_iff.mpr ⟨by rw [two_smul ℕ,add_eq_zero_iff_eq_neg]; exact x.self_inverse,
    x.value_ne_zero⟩

theorem represented (x : LowRankPointed.Involution) : x.value ∈ wittAt x.val.rank := by
  let m := x.val.positive.modular
  have e : m.wittClass = x.value :=
    m.nondegenerateModel.wittClass_eq (M := x.val.wittModel) LinearBraidedEquivalence.refl
  rw [← e]
  exact mem_wittAt m x.val.rank_model

end LowRankPointed.Involution

namespace LowRankModular

theorem neg_mem_wittAt {w : WittGroup ℂ} {n : ℕ} (h : w ∈ wittAt n) :
    -w ∈ wittAt n := by
  obtain ⟨P,rfl⟩ := mem_wittAt_iff.mp h
  have m : P.twist.IsModular ℂ := P.modular.modular
  have e := m.reverse_wittClass
  let mr := m.reverse
  let := reverseBraiding P.carrier
  exact e ▸ mem_wittAt mr P.rank_eq

theorem neg_mem_wittAt_iff {w : WittGroup ℂ} {n : ℕ} :
    -w ∈ wittAt n ↔ w ∈ wittAt n :=
  ⟨fun h => neg_neg w ▸ neg_mem_wittAt h,neg_mem_wittAt⟩

namespace WittLabel

theorem exists_reverse (x : WittLabel) : ∃ y : WittLabel, y.value = -x.value := by
  obtain ⟨P,e⟩ := WittModels.realize le_rfl x
  rw [← e]
  obtain ⟨q,h⟩ := neg_mem_wittAt (mem_wittAt_iff.mpr ⟨P.2,rfl⟩)
  obtain ⟨i,w⟩ := of_class P.1.property.1 P.1.property.2 q
  exact ⟨i,w.trans h⟩

def reverse (x : WittLabel) : WittLabel := (exists_reverse x).choose

@[simp] theorem reverse_value (x : WittLabel) : x.reverse.value = -x.value :=
  (exists_reverse x).choose_spec

@[simp] theorem reverse_reverse (x : WittLabel) : x.reverse.reverse = x := by
  apply value_injective
  rw [reverse_value,reverse_value,neg_neg]

theorem self_inverse_iff (x : WittLabel) :
    x.reverse = x ↔ x.value = 0 ∨ ∃ i : LowRankPointed.Involution, x.value = i.value := by
  rw [← value_injective.eq_iff,reverse_value,eq_comm]
  constructor
  · intro eq
    obtain ⟨P,e⟩ := WittModels.realize le_rfl x
    rw [← e] at eq ⊢
    have m : P.2.twist.IsModular ℂ := P.2.modular.modular
    rcases (m.wittClass_self_inverse_iff (P.2.rank_eq.le.trans P.1.property.2)).mp eq with z|⟨i,⟨E⟩⟩
    · exact .inl z
    exact .inr ⟨i,m.nondegenerateModel.wittClass_eq (M := i.val.wittModel) E⟩
  · rintro (z|⟨i,w⟩)
    · rw [z,neg_zero]
    rw [w]
    exact i.self_inverse

abbrev Fixed := {x : WittLabel // x.reverse = x}

def vacuum : Fixed :=
  ⟨.inl (), (self_inverse_iff _).mpr (.inl rfl)⟩

def pointed (i : LowRankPointed.Involution) : Fixed := by
  let q := i.represented.choose
  let x := of_class (rank_bounds i.val).1 (rank_bounds i.val).2 q
  exact ⟨x.choose,(self_inverse_iff _).mpr (.inr ⟨i,x.choose_spec.trans i.represented.choose_spec⟩)⟩

theorem pointed_value (i : LowRankPointed.Involution) : (pointed i).val.value = i.value :=
  (of_class (rank_bounds i.val).1 (rank_bounds i.val).2 i.represented.choose).choose_spec.trans
    i.represented.choose_spec

def fixedEquiv : (Unit ⊕ LowRankPointed.Involution) ≃ Fixed :=
  Equiv.ofBijective (Sum.elim (fun _ => vacuum) pointed) (by
    have ne (i) : pointed i ≠ vacuum :=
      fun h => i.value_ne_zero ((pointed_value i).symm.trans
        (congrArg (fun u : Fixed => u.val.value) h))
    constructor
    · rintro (⟨⟩|i) (⟨⟩|j) h
      · rfl
      · exact (ne j h.symm).elim
      · exact (ne i h).elim
      exact congrArg Sum.inr (LowRankPointed.Involution.value_injective
        ((pointed_value i).symm.trans
          ((congrArg (fun u : Fixed => u.val.value) h).trans (pointed_value j))))
    · rintro ⟨x,h⟩
      rcases (self_inverse_iff x).mp h with z|⟨i,e⟩
      · exact ⟨.inl (),Subtype.ext (value_injective z.symm)⟩
      exact ⟨.inr i,Subtype.ext (value_injective ((pointed_value i).trans e.symm))⟩)

theorem card_fixed : Nat.card Fixed = 4 := by
  rw [Nat.card_congr fixedEquiv.symm,Nat.card_eq_fintype_card,Fintype.card_sum,
    Fintype.card_unit,LowRankPointed.Involution.card]

end WittLabel
end LowRankModular
end CatLib
