/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:51:49 +08:00
-/
module

public import CatLib.Classification.Modular.WittFive
public import CatLib.Classification.Modular.WittReversal

/-! # A Witt comparison which needs no choice of algebra

Apart from an ordinary braided equivalence there are only two reasons
for two modular categories of rank at most five to be Witt equivalent.
Both may reduce to vector spaces, or both may reduce to the same
orientation of the metric group of order three. The latter test uses
only a braided equivalence at rank three or the level-four bracket
parameter at rank five.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory LowRankModular LowRankPointed SlTwo SlTwo.LevelFour
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

namespace LowRankModular

/-- A rank-one category, or a rank-four category with a proper connected
étale algebra. -/
def ReducesToVacuum (C : Type*) [Category* C] [BraidedFusionCategory ℂ C] : Prop :=
  Nat.card (SimpleClass C) = 1 ∨
    (Nat.card (SimpleClass C) = 4 ∧ ¬ IsCompletelyAnisotropic ℂ C)

/-- The two kinds of representative for an oriented order-three line.
In the level-four case any numbering of the prescribed table gives
the same test. -/
def ReducesToThree (C : Type*) [Category* C] [BraidedFusionCategory ℂ C] (i : Fin 2) : Prop :=
  Nonempty (LinearBraidedEquivalence ℂ C (Three.label i).Model) ∨
    ∃ (e : Weight 4 ≃ SimpleClass C) (h : categoryTable ℂ e = SlTwo.table 4),
      (bracket e h ^ 2) ^ 4 = Three.coordinate i

end LowRankModular

namespace RibbonStructure.IsModular
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {r : RibbonStructure C} (m : r.IsModular ℂ) (hi : Nat.card (SimpleClass C) ≤ 5)

include hi

theorem reducesToVacuum_iff : ReducesToVacuum C ↔ m.wittClass = 0 :=
  (m.wittClass_eq_zero_iff hi).symm

/-- The only nonminimal representatives outside the trivial class are
the level-four models. -/
theorem witt_reductions :
    (2 ≤ Nat.card (SimpleClass C) ∧ IsCompletelyAnisotropic ℂ C) ∨ m.wittClass = 0 ∨
      ∃ e : Weight 4 ≃ SimpleClass C, categoryTable ℂ e = SlTwo.table 4 := by
  let := SimpleClass.fintype ℂ C
  have p : 0 < Nat.card (SimpleClass C) :=
    Nat.card_pos_iff.mpr ⟨⟨fusionUnitClass ℂ⟩,inferInstance⟩
  by_cases z : Nat.card (SimpleClass C) = 1
  · exact .inr (.inl (m.wittClass_eq_zero_of_rank_one z))
  by_cases a : IsCompletelyAnisotropic ℂ C
  · exact .inl ⟨by omega,a⟩
  by_cases h : Nat.card (SimpleClass C) = 5
  · exact .inr (.inr ((Five.nonminimal_iff m h).mp a))
  have b := mt m.anisotropic_of_rank_two_or_three a
  exact .inr (.inl ((m.wittClass_eq_zero_iff hi).mpr (.inr ⟨by omega,a⟩)))

theorem reducesToThree_iff (i : Fin 2) : ReducesToThree C i ↔ m.wittClass = Three.value i := by
  let M := (Three.label i).wittModel
  have t := m.nondegenerateModel.wittClass_eq_iff_braided M
  constructor
  · rintro (E|⟨e,h,w⟩)
    · exact m.nondegenerateModel.wittClass_eq (M := M) E.some.symm
    exact (SlTwo.LevelFour.wittClass_iff e h m i).mpr w
  · intro eq
    rcases m.witt_reductions hi with ⟨_,a⟩|z|⟨e,h⟩
    · left
      apply (t a ((Three.label i).anisotropic Nat.prime_three)).mp
      rw [NondegenerateBraidedFusion.wittClass_model]
      exact eq
    · have zero := eq.symm.trans z
      exact (Three.value_ne_neg i (by rw [zero,neg_zero])).elim
    exact .inr ⟨e,h,(SlTwo.LevelFour.wittClass_iff e h m i).mp eq⟩

private theorem minimal_outside (z : m.wittClass ≠ 0)
    (t : ¬ ∃ i, m.wittClass = Three.value i) : IsCompletelyAnisotropic ℂ C := by
  rcases m.witt_reductions hi with ⟨_,a⟩|eq|⟨e,h⟩
  · exact a
  · exact (z eq).elim
  exact (t ⟨_,SlTwo.LevelFour.wittClass_eq e h m⟩).elim

variable {D : Type*} [Category* D] [BraidedFusionCategory ℂ D]
    {s : RibbonStructure D} (n : s.IsModular ℂ) (hd : Nat.card (SimpleClass D) ≤ 5)

include hd

/-- An intrinsic comparison of the two input categories. No Witt-class
equalities, local module categories or choices of algebra occur in the test. -/
theorem wittClass_eq_iff_categories :
    m.wittClass = n.wittClass ↔
      Nonempty (LinearBraidedEquivalence ℂ C D) ∨
      (ReducesToVacuum C ∧ ReducesToVacuum D) ∨
      ∃ i, ReducesToThree C i ∧ ReducesToThree D i := by
  simp only [m.reducesToVacuum_iff hi,n.reducesToVacuum_iff hd,
    m.reducesToThree_iff hi,n.reducesToThree_iff hd]
  constructor
  · intro e
    by_cases z : m.wittClass = 0
    · exact .inr (.inl ⟨z,e.symm.trans z⟩)
    by_cases t : ∃ i, m.wittClass = Three.value i
    · obtain ⟨i,w⟩ := t
      exact .inr (.inr ⟨i,w,e.symm.trans w⟩)
    exact .inl ((m.wittClass_eq_iff_braided n (m.minimal_outside hi z t)
      (n.minimal_outside hd (e ▸ z) (e ▸ t))).mp e)
  · rintro (E|⟨p,q⟩|⟨_,p,q⟩)
    · exact m.wittClass_congr n E.some
    · exact p.trans q.symm
    exact p.trans q.symm

/-- For inverse classes the same test reverses the braiding of the second
category and interchanges the two order-three coordinates. -/
theorem wittClass_eq_neg_iff_categories :
    m.wittClass = -n.wittClass ↔
      (letI := reverseBraiding D
       Nonempty (LinearBraidedEquivalence ℂ C D)) ∨
      (ReducesToVacuum C ∧ ReducesToVacuum D) ∨
      ∃ i, ReducesToThree C i ∧ ReducesToThree D (1-i) := by
  have nr := n.reverse
  have e := n.reverse_wittClass
  have b := n.reducesToVacuum_iff hd
  have c := n.reducesToThree_iff hd
  let := reverseBraiding D
  let := BraidedFusionCategory.ofExisting ℂ D
  have t := m.wittClass_eq_iff_categories hi nr hd
  simp only [nr.reducesToVacuum_iff hd,nr.reducesToThree_iff hd,e,
    neg_zero,neg_eq_iff_eq_neg,← Three.value_neg] at t
  simpa only [b,c] using t

end RibbonStructure.IsModular
end CatLib
