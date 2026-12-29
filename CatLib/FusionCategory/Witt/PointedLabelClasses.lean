/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:42:55 +08:00
-/
module

public import CatLib.FusionCategory.Witt.PointedLabels
public import CatLib.FusionCategory.Witt.PointedField
public import CatLib.Classification.Modular.Pointed.Classes

/-! # The small pointed Witt classes

Among ranks two through five the fifteen nondegenerate pointed braided
classes give fourteen Witt classes. Precisely the toric code and the pair
of opposite semions coalesce. All ranks and counts refer to the existence
of a pointed representative and are invariant under change of ground field.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed
open CategoryTheory Witt Signature.Pointed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
local notation "J" => classOf Ising.model

/-- Keep the prime-rank rows. Replace the square-rank rows by their
eighth-root indices. -/
abbrev WittRow := {a : Label // a.rank ≠ 4} ⊕ Fin 8

def Label.wittRow (a : Label) : WittRow :=
  if h : a.rank = 4 then .inr ⟨a.fourIndex,a.fourIndex_lt⟩ else .inl ⟨a,h⟩

def WittRow.rank : WittRow → ℕ
  | .inl a => a.val.rank
  | .inr _ => 4

def WittRow.value : WittRow → WittGroup ℂ
  | .inl a => a.val.witt.val
  | .inr i => (2*i.val) • (J)

@[simp] theorem Label.wittRow_rank (a : Label) : a.wittRow.rank = a.rank := by
  unfold wittRow
  split <;> simp [WittRow.rank, *]

@[simp] theorem Label.wittRow_value (a : Label) : a.wittRow.value = a.witt.val := by
  unfold wittRow
  split
  · exact (four_class (by assumption)).symm
  · rfl

theorem wittRow_surjective : Function.Surjective Label.wittRow := by
  unfold Function.Surjective
  decide +kernel

private theorem prime_rank (a : Label) (h : a.rank ≠ 4) : a.rank.Prime := by
  revert a
  decide +kernel

private theorem square_rank (a : Label) :
    a.rank = 4 ↔ ∀ σ, Signature.fp σ a.witt.val = 0 := by
  rw [a.witt_presents.signature]
  refine ⟨fun e => ⟨2,e⟩,?_⟩
  rintro ⟨n,p⟩
  by_contra ne
  exact (show IsSquare a.rank from ⟨n,p.trans (sq n)⟩).not_prime (prime_rank a ne).prime

theorem Label.witt_eq_iff (a b : Label) :
    classOf a.wittModel = classOf b.wittModel ↔ a.wittRow = b.wittRow := by
  change a.witt.val = b.witt.val ↔ _
  refine ⟨fun e => ?_,fun e => by rw [← wittRow_value,e,wittRow_value]⟩
  have r : a.rank = 4 ↔ b.rank = 4 := by rw [square_rank,square_rank,e]
  by_cases h : a.rank = 4
  · have g := r.mp h
    rw [four_class h,four_class g] at e
    have z : (⟨2*a.fourIndex,by have := a.fourIndex_lt; omega⟩ : Fin 16) =
        ⟨2*b.fourIndex,by have := b.fourIndex_lt; omega⟩ := Fermionic.distinct e
    have t : a.fourIndex = b.fourIndex := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      (congrArg Fin.val z)
    simp [wittRow,h,g,t]
  exact congrArg _ ((prime_eq_iff (prime_rank a h) (prime_rank b (mt r.mpr h))).mp
    (Subtype.ext e))

theorem WittRow.value_injective : Function.Injective value := by
  intro i j h
  obtain ⟨a,rfl⟩ := wittRow_surjective i
  obtain ⟨b,rfl⟩ := wittRow_surjective j
  rw [Label.wittRow_value,Label.wittRow_value] at h
  exact (a.witt_eq_iff b).mp h

/-- Exactly one pair of inequivalent braided rows has the same Witt class. -/
theorem Label.witt_eq_cases (a b : Label) :
    classOf a.wittModel = classOf b.wittModel ↔
      a = b ∨ (a = ⟨.kleinFour,0⟩ ∧ b = ⟨.kleinFour,3⟩) ∨
        (a = ⟨.kleinFour,3⟩ ∧ b = ⟨.kleinFour,0⟩) := by
  rw [witt_eq_iff]
  revert a b
  decide +kernel

namespace Modular

/-- Forget the choice of ribbon structure on a pointed modular input. -/
abbrev wittModel (P : Modular) : Witt.Model ℂ := by
  let := BraidedFusionCategory.ofExisting ℂ P.carrier
  exact ofCategory ℂ P.carrier (P.ribbon.isModular_iff_isMugerNondegenerate.mp P.modular)

theorem witt_class (P : Modular) :
    classOf P.wittModel = P.row.label.wittRow.value := by
  rw [Label.wittRow_value]
  exact (of_equivalence (X:=P.row.label.wittModel) (Y:=P.wittModel) P.realizes_braided.some).symm

/-- Classification of the actual modular categories up to Witt equivalence. -/
theorem witt_classified : ClassifiedBy (Setoid.ker fun P : Modular => classOf P.wittModel)
    (fun P => P.row.label.wittRow) (fun _ => True) where
  equiv_iff P Q := by
    change classOf P.wittModel = classOf Q.wittModel ↔ _
    rw [witt_class,witt_class,WittRow.value_injective.eq_iff]
  exists_iff i := by
    obtain ⟨a,rfl⟩ := wittRow_surjective i
    exact ⟨fun _ => ⟨model a.positive,by simp⟩,fun _ => trivial⟩

end Modular

/-- A class in this rank range is represented by the corresponding
metric row, and the rank can be recovered from the class. -/
theorem presents_iff_row {x : WittGroup ℂ} {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 5) :
    Presents x n ↔ ∃ i : WittRow, i.rank = n ∧ i.value = x := by
  constructor
  · rintro ⟨X,rfl,pt,d⟩
    let := PointedFusionCategory.ofExisting ℂ X.C pt
    have c : Nat.card (SimpleClass X.C) = n :=
      Nat.cast_injective (R:=ℝ) ((X.pointed_iff_nat_card.mp pt).symm.trans d)
    obtain ⟨a,h,_⟩ := braided_classification X.nd (by rwa [c]) (by rwa [c])
    refine ⟨a.wittRow,by rw [Label.wittRow_rank]; exact (Label.rank_of_equivalent h).trans c,?_⟩
    rw [Label.wittRow_value]
    exact of_equivalence (X:=a.wittModel) (Y:=X) h.some
  rintro ⟨i,rfl,rfl⟩
  obtain ⟨a,rfl⟩ := wittRow_surjective i
  rw [Label.wittRow_rank,Label.wittRow_value]
  exact a.witt_presents

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]

/-- A fixed-rank classifier over any algebraically closed field of
characteristic zero. The coordinate orientation uses scalar transport. -/
def wittAtRank (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 5) :
    {i : WittRow // i.rank = n} ≃ {x : WittGroup k // Presents x n} := by
  let f (i : {i : WittRow // i.rank = n}) : {x : WittGroup k // Presents x n} :=
    ⟨(fieldComparison k).symm i.val.value,by
      rw [← fieldComparison_presents k,(fieldComparison k).apply_symm_apply]
      exact (presents_iff_row lo hi).mpr ⟨i.val,i.property,rfl⟩⟩
  refine Equiv.ofBijective f ⟨fun _ _ e => Subtype.ext (WittRow.value_injective
    ((fieldComparison k).symm.injective (congrArg Subtype.val e))),?_⟩
  intro x
  obtain ⟨i,h,t⟩ := (presents_iff_row lo hi).mp ((fieldComparison_presents k _ _).mpr x.property)
  exact ⟨⟨i,h⟩,Subtype.ext ((fieldComparison k).symm_apply_eq.mpr t)⟩

theorem witt_counts :
    Nat.card {x : WittGroup k // Presents x 2} = 2 ∧
    Nat.card {x : WittGroup k // Presents x 3} = 2 ∧
    Nat.card {x : WittGroup k // Presents x 4} = 8 ∧
    Nat.card {x : WittGroup k // Presents x 5} = 2 := by
  rw [← Nat.card_congr (wittAtRank k 2 (by decide) (by decide)),
    ← Nat.card_congr (wittAtRank k 3 (by decide) (by decide)),
    ← Nat.card_congr (wittAtRank k 4 (by decide) (by decide)),
    ← Nat.card_congr (wittAtRank k 5 (by decide) (by decide))]
  simp only [Nat.card_eq_fintype_card]
  decide +kernel

/-- Fourteen classes altogether, as an actual quotient of pointed
modular categories by equality in the Witt group. -/
theorem card_witt_classes :
    Nat.card (Quotient (Setoid.ker fun P : Modular => classOf P.wittModel)) = 14 := by
  rw [Nat.card_congr Modular.witt_classified.classesEquiv,Nat.card_eq_fintype_card]
  decide +kernel

end CatLib.LowRankPointed
