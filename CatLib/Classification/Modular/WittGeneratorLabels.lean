/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:17:41 +08:00
-/
module

public import CatLib.Classification.Modular.WittFiniteLabels
public import CatLib.FusionCategory.Witt.AdjointCoordinates

/-! # Low-rank labels in terms of the Witt generators

There are 32 oriented adjoint classes. The additional non-torsion
classes come from rank two products, either two equal Fibonacci factors,
two distinct factors up to reversal, or a Fibonacci factor and a semion.
A Fibonacci factor paired with its reverse gives the vacuum.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankModular
open Witt WZW.Generation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
local notation "p₂" => (Subtype.mk 2 Nat.prime_two : Nat.Primes)

/-- The adjoint SU(2) families at levels 3, 5, 7 and 9 and the adjoint
SU(3) family at level 4. -/
abbrev freePart := Adjoint.subgroup Adjoint.smallLevels

abbrev FibLetter := Fin 2 × Bool
abbrev AdjointLetter := Adjoint.Index Adjoint.smallLevels × Bool
abbrev FreeLabel := AdjointLetter ⊕ FibLetter ⊕ Bool × Bool
abbrev GeneratorLabel := FiniteLabel ⊕ FreeLabel ⊕ FibLetter × Bool

theorem freeIndex_finite : Finite (Adjoint.Index Adjoint.smallLevels) :=
  (Nat.card_pos_iff.mp (Adjoint.small_rank.symm ▸ (by decide : 0 < 16))).2

theorem FreeLabel.card : Nat.card FreeLabel = 40 := by
  let := freeIndex_finite
  simp only [FreeLabel,AdjointLetter,FibLetter,Nat.card_sum,Nat.card_prod,
    Adjoint.small_rank,Nat.card_fin,show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card];decide]

theorem GeneratorLabel.card : Nat.card GeneratorLabel = 70 := by
  let := freeIndex_finite
  rw [GeneratorLabel,Nat.card_sum,FiniteLabel.card,Nat.card_sum,FreeLabel.card,
    Nat.card_eq_fintype_card (α:=FibLetter × Bool)]
  decide

theorem oriented_mem {A : Type*} [AddCommGroup A] {H : AddSubgroup A}
    (b : Bool) {x : A} (m : x ∈ H) : oriented b x ∈ H := by
  cases b
  · exact m
  exact H.neg_mem m

theorem family_oriented {n : ℕ} (F : PrimitiveFamily n) (z : RootLabel n) :
    ∃ b, oriented b (classOf (F.generator (RootPair.ofRoot z))) = classOf (F.model z) := by
  rcases F.generator_or_reverse z with e|e
  · exact ⟨false,e⟩
  exact ⟨true,neg_eq_iff_eq_neg.mpr e⟩

namespace FibLetter

/-- Choose an order of the two pairs of reciprocal fifth roots. -/
def pairs : Fin 2 ≃ RootPair 5 := by
  let := RootPair.finite (by decide : 2 < 5)
  exact (Finite.equivFinOfCardEq ((RootPair.card (by decide : 2 < 5)).trans
    (by decide : Nat.totient 5 / 2 = 2))).symm

def value (a : FibLetter) : WittGroup ℂ :=
  oriented a.2 (classOf ((Adjoint.two 0).generator (pairs a.1)))

theorem of_root (z : RootLabel 5) : ∃ i, value i = classOf ((Adjoint.two 0).model z) := by
  obtain ⟨b,e⟩ := family_oriented (Adjoint.two 0) z
  refine ⟨⟨pairs.symm (RootPair.ofRoot z),b⟩,?_⟩
  simp only [value,Equiv.apply_symm_apply]
  exact e

theorem mem (i : FibLetter) : value i ∈ freePart :=
  oriented_mem _ (Adjoint.two_le Adjoint.smallLevels 0 ((Adjoint.two 0).mem _))

end FibLetter

namespace FreeLabel

def value : FreeLabel → WittGroup ℂ
  | .inl ⟨i,b⟩ => oriented b (classOf (Adjoint.generator Adjoint.smallLevels i))
  | .inr (.inl a) => FibLetter.value a + FibLetter.value a
  | .inr (.inr (a,b)) => FibLetter.value (0,a) + FibLetter.value (1,b)

theorem mem (a : FreeLabel) : value a ∈ freePart := by
  rcases a with ⟨i,b⟩|(a|⟨a,b⟩)
  · exact oriented_mem _ ((le_iSup (fun t =>
      AddSubgroup.zmultiples (classOf (Adjoint.generator Adjoint.smallLevels t))) i)
      (AddSubgroup.mem_zmultiples _))
  · exact freePart.add_mem (FibLetter.mem _) (FibLetter.mem _)
  exact freePart.add_mem (FibLetter.mem _) (FibLetter.mem _)

theorem of_two (i : Fin 4) (z : RootLabel (Adjoint.level i.val+2)) :
    ∃ a, value a = classOf ((Adjoint.two i.val).model z) := by
  obtain ⟨b,e⟩ := family_oriented (Adjoint.two i.val) z
  exact ⟨.inl ⟨.inl ⟨i,RootPair.ofRoot z⟩,b⟩,e⟩

theorem of_three (z : RootLabel 7) :
    ∃ a, value a = classOf (Adjoint.three.model z) := by
  obtain ⟨b,e⟩ := family_oriented Adjoint.three z
  exact ⟨.inl ⟨.inr (RootPair.ofRoot z),b⟩,e⟩

end FreeLabel

namespace GeneratorLabel

def value : GeneratorLabel → WittGroup ℂ
  | .inl i => FiniteLabel.value i
  | .inr (.inl i) => FreeLabel.value i
  | .inr (.inr (i,b)) => FibLetter.value i + oriented b (primeLine p₂).val

theorem mem (a : GeneratorLabel) : value a ∈ freePart ⊔ finitePart := by
  rcases a with i|(j|⟨u,b⟩)
  · exact AddSubgroup.mem_sup_right (FiniteLabel.mem i)
  · exact AddSubgroup.mem_sup_left (FreeLabel.mem j)
  exact AddSubgroup.mem_sup.mpr ⟨_,FibLetter.mem u,_,FiniteLabel.mem (.inr (.inl b)),
    congrArg (_ + ·) (FiniteLabel.semion b)⟩

theorem zero : ∃ i, value i = 0 :=
  ⟨.inl (.inl 0),by simp [value]⟩

private theorem same (i : Fin 2) (a b : Bool) :
    ∃ t, value t = FibLetter.value (i,a) + FibLetter.value (i,b) := by
  by_cases e : a = b
  · subst b
    exact ⟨.inr (.inl (.inr (.inl (i,a)))),rfl⟩
  obtain ⟨t,h⟩ := zero
  refine ⟨t,?_⟩
  cases a <;> cases b <;> simp_all [FibLetter.value,oriented]

theorem pair (a b : FibLetter) : ∃ t, value t = FibLetter.value a + FibLetter.value b := by
  obtain ⟨i,a⟩ := a
  obtain ⟨j,b⟩ := b
  fin_cases i <;> fin_cases j
  · exact same 0 a b
  · exact ⟨.inr (.inl (.inr (.inr (a,b)))),rfl⟩
  · exact ⟨.inr (.inl (.inr (.inr (b,a)))),add_comm (FibLetter.value (0,b)) _⟩
  exact same 1 a b

end GeneratorLabel
end CatLib.LowRankModular
