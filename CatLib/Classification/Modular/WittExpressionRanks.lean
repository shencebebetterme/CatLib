/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:33:18 +08:00
-/
module

public import CatLib.Classification.Modular.WittOrders
public import CatLib.Classification.Modular.WittModelRanks
public import CatLib.Classification.Modular.WittInvolutions

/-! # Ranks of the generator expressions

Every label has a representative at its specified rank. The only
additional occurrences among ranks two through five come from condensing
the level-four SU(2) models to the two metric groups of order three.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankModular
open CategoryTheory Witt Signature.Pointed WZW.Generation LowRankPointed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
local notation "p₂" => (Subtype.mk 2 Nat.prime_two : Nat.Primes)
local notation "p₃" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)

theorem oriented_mem_wittAt {x : WittGroup ℂ} {n : ℕ} (b : Bool) (h : x ∈ wittAt n) :
    oriented b x ∈ wittAt n := by
  cases b
  · exact h
  exact neg_mem_wittAt h

theorem semion_mem (b : Bool) : oriented b (primeLine p₂).val ∈ wittAt 2 :=
  oriented_mem_wittAt b (pointed_mem_wittAt le_rfl (by decide) (primeLine_presents p₂))

namespace FiniteLabel

def rank : FiniteLabel → ℕ
  | .inl i => if Even i.val then 4 else 3
  | .inr (.inl _) => 2
  | .inr (.inr (.inl _)) => 3
  | .inr (.inr (.inr _)) => 5

theorem rank_mem (i : FiniteLabel) : i.value ∈ wittAt i.rank := by
  rcases i with a|(b|b|b)
  · rw [ising,rank]
    have m : (SuperWitt.isingEquiv a).val ∈ isingSubgroup ℂ := by
      rw [← Fermionic.kernel_eq_isingSubgroup]
      exact (SuperWitt.isingEquiv a).property
    split
    next h =>
      exact pointed_mem_wittAt (by decide) (by decide)
        (pointed_four_iff.mpr ⟨m,(SuperWitt.isingEquiv_pointed_iff a).mpr h⟩)
    next h =>
      obtain ⟨z,e,_⟩ := (Ising.existsUnique_charge_iff _).mpr
        ⟨m,mt (SuperWitt.isingEquiv_pointed_iff a).mp h⟩
      rw [← e]
      have t : z.model.IsIsingType := Ising.marking_iff.mp ⟨z.marking⟩
      exact model_mem_wittAt z.ribbon t.rank
  · rw [semion]
    exact semion_mem b
  · rw [three]
    exact oriented_mem_wittAt b (pointed_mem_wittAt (by decide : 2 ≤ 3) (by decide : 3 ≤ 5)
      (primeLine_presents p₃))
  rw [five]
  cases b
  · have e := Label.mem_wittAt ⟨.cyclicFive,0⟩
    rw [Label.cyclicFive_zero] at e
    exact e
  have e := Label.mem_wittAt ⟨.cyclicFive,1⟩
  rw [Label.cyclicFive_one] at e
  simp only [↓reduceIte,add_zero]
  exact e

end FiniteLabel

theorem even_mem_wittAt (i : ℕ) (z : RootPair (Witt.Adjoint.level i+2)) :
    classOf ((Witt.Adjoint.two i).generator z) ∈ wittAt (i+2) := by
  obtain ⟨r,_,_⟩ := SlTwo.even_unique_ribbon (ℓ:=Witt.Adjoint.level i)
    (by unfold Witt.Adjoint.level;omega) (by unfold Witt.Adjoint.level;omega)
    (Witt.Adjoint.labels i z.root) (Witt.Adjoint.table i z.root)
  exact model_mem_wittAt r (Witt.Adjoint.rank i z.root)

theorem FibLetter.rank_mem (a : FibLetter) : a.value ∈ wittAt 2 :=
  oriented_mem_wittAt a.2 (even_mem_wittAt 0 (pairs a.1))

namespace FreeLabel

def rank : FreeLabel → ℕ
  | .inl (.inl ⟨i,_⟩,_) => i.val + 2
  | .inl (.inr _,_) => 5
  | .inr _ => 4

theorem rank_mem (a : FreeLabel) : a.value ∈ wittAt a.rank := by
  rcases a with ⟨⟨i,z⟩|z,b⟩|(u|⟨u,v⟩)
  · exact oriented_mem_wittAt b (even_mem_wittAt i.val z)
  · apply oriented_mem_wittAt
    apply model_mem_wittAt (X:=AdjointThreeFour.WittFamily.model z.root)
      (AdjointThreeFour.WittFamily.twist z.root)
    exact (Nat.card_congr (AdjointThreeFour.WittFamily.labels z.root).symm).trans (Nat.card_fin _)
  · exact add_mem_wittAt u.rank_mem u.rank_mem
  exact add_mem_wittAt (FibLetter.rank_mem (0,u)) (FibLetter.rank_mem (1,v))

end FreeLabel

namespace GeneratorLabel

def rank : GeneratorLabel → ℕ
  | .inl i => i.rank
  | .inr (.inl i) => i.rank
  | .inr (.inr _) => 4

def shared : GeneratorLabel → Bool
  | .inl (.inr (.inr (.inl _))) => true
  | _ => false

theorem rank_mem (a : GeneratorLabel) : a.value ∈ wittAt a.rank := by
  rcases a with i|(j|⟨u,b⟩)
  · exact i.rank_mem
  · exact j.rank_mem
  exact add_mem_wittAt u.rank_mem (semion_mem b)

theorem bounds (a : GeneratorLabel) : 2 ≤ a.rank ∧ a.rank ≤ 5 := by
  rcases a with i|(j|u)
  · exact (by decide +kernel : ∀ b : FiniteLabel, 2 ≤ b.rank ∧ b.rank ≤ 5) i
  · rcases j with ⟨⟨i,z⟩|z,b⟩|t <;> simp only [rank,FreeLabel.rank] <;> omega
  exact ⟨(by decide : 2 ≤ 4),(by decide : 4 ≤ 5)⟩

private theorem three_value (j : Fin 2) :
    value (.inl (.inr (.inr (.inl (decide (j = 1)))))) = Three.value j := by
  fin_cases j
  · exact (FiniteLabel.three false).trans (congrArg Subtype.val Label.cyclicThree_zero.symm)
  exact (FiniteLabel.three true).trans Label.cyclicThree_one.symm

theorem shared_iff (a : GeneratorLabel) :
    a.shared = true ↔ ∃ i : Fin 2, Three.value i = a.value := by
  constructor
  · intro h
    rcases a with ((x|y|b|z)|u) <;> simp only [shared] at h <;> try contradiction
    cases b
    · exact ⟨0,(three_value 0).symm⟩
    exact ⟨1,(three_value 1).symm⟩
  rintro ⟨i,h⟩
  rw [← value_injective ((three_value i).trans h)]
  rfl

theorem rank_of_shared (a : GeneratorLabel) (e : a.shared = true) : a.rank = 3 := by
  obtain ⟨i,h⟩ := a.shared_iff.mp e
  rw [← value_injective ((three_value i).trans h)]
  rfl

def Occurs (a : GeneratorLabel) (n : ℕ) : Prop :=
  a.rank = n ∨ a.shared = true ∧ n = 5

instance (a : GeneratorLabel) (n : ℕ) : Decidable (a.Occurs n) := by
  unfold Occurs
  infer_instance

theorem mem_iff (a : GeneratorLabel) {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 5) :
    a.value ∈ wittAt n ↔ a.Occurs n := by
  rw [Occurs]
  constructor
  · intro h
    rcases lt_trichotomy a.rank n with l|e|l
    · obtain ⟨_,t,z⟩ := (common_witt_iff a.bounds.1 l hi).mp ⟨a.rank_mem,h⟩
      exact .inr ⟨a.shared_iff.mpr z,t⟩
    · exact .inl e
    obtain ⟨_,t,z⟩ := (common_witt_iff lo l a.bounds.2).mp ⟨h,a.rank_mem⟩
    have := a.rank_of_shared (a.shared_iff.mpr z)
    omega
  rintro (rfl|⟨s,rfl⟩)
  · exact a.rank_mem
  exact ((common_witt_iff (by decide : 2 ≤ 3) (by decide : 3 < 5) le_rfl).mpr
    ⟨rfl,rfl,a.shared_iff.mp s⟩).2

end GeneratorLabel
end CatLib.LowRankModular
