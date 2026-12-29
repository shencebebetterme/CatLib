/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:40:53 +08:00
-/
module

public import CatLib.Classification.Modular.StandardClasses

/-!
# Sharp bounds for families of modular categories

A collection in any universes has at most as many classes as the universal
quotient. Equality holds exactly when the collection realizes every class.
Repetitions in the collection do not affect the criterion.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularRankModel
open CategoryTheory TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

private theorem card_of_complete_invariant {I X : Type*} [Finite X] (s : Setoid I)
    (f : I → X) (h : ∀ i j, s.r i j ↔ f i = f j) :
    Nat.card (Quotient s) ≤ Nat.card X ∧
    (Nat.card (Quotient s) = Nat.card X ↔ Function.Surjective f) := by
  let g := Quotient.lift (s := s) f (fun i j => (h i j).mp)
  have inj : Function.Injective g := by
    intro x y e
    obtain ⟨i,rfl⟩ := Quotient.exists_rep x
    obtain ⟨j,rfl⟩ := Quotient.exists_rep y
    exact Quotient.sound ((h i j).mpr e)
  refine ⟨Nat.card_le_card_of_injective g inj, ?_⟩
  constructor
  · intro e x
    obtain ⟨y,hy⟩ := ((Nat.bijective_iff_injective_and_card g).mpr ⟨inj,e⟩).2 x
    obtain ⟨i,rfl⟩ := Quotient.exists_rep y
    exact ⟨i,hy⟩
  · intro ht
    refine Nat.card_eq_of_bijective g ⟨inj,?_⟩
    intro x
    obtain ⟨i,hi⟩ := ht x
    exact ⟨Quotient.mk _ i,hi⟩

variable {n : ℕ} {I : Type*} {C : I → Type*}
  [∀ i, Category* (C i)] [∀ i, FusionCategory ℂ (C i)] [∀ i, BraidedCategory (C i)]
  {r : ∀ i, RibbonStructure (C i)}
  (h : ∀ i, (r i).IsModular ℂ) (rank : ∀ i, Nat.card (SimpleClass (C i)) = n)

include h rank

theorem ribbon_family_card :
    Nat.card (Quotient (RibbonStructure.familySetoid ℂ r)) ≤ Nat.card (Classes.{1} n) ∧
    (Nat.card (Quotient (RibbonStructure.familySetoid ℂ r)) = Nat.card (Classes.{1} n) ↔
      ∀ P : ModularRankModel.{1} n, ∃ i, IsRibbonEquivalent ℂ (r i).θ P.twist.θ) := by
  let : Finite (Classes.{1} n) := finite_ribbon_quotient_of_rank_le (n := n)
    (C := fun P : ModularRankModel.{1} n => P.carrier) twist
    (fun P => ((Nat.card_congr P.numbering.symm).trans (Nat.card_fin _)).le)
  have a := card_of_complete_invariant (RibbonStructure.familySetoid ℂ r)
    (fun i => ribbonClassOf (h i) (rank i))
    (fun i j => (RibbonStructure.equivalentOver_iff_isRibbonEquivalent ℂ (r i) (r j)).trans
      (ribbonClassOf_eq_iff _ _ _ _).symm)
  refine ⟨a.1,a.2.trans ?_⟩
  rw [Function.Surjective,Quotient.forall]
  refine forall_congr' fun P => exists_congr fun i => ?_
  rw [← ribbonClassOf_model P,ribbonClassOf_eq_iff]

theorem braided_family_card :
    Nat.card (Quotient (LinearBraidedEquivalence.familySetoid ℂ C)) ≤
      Nat.card (BraidedClasses.{1} n) ∧
    (Nat.card (Quotient (LinearBraidedEquivalence.familySetoid ℂ C)) =
      Nat.card (BraidedClasses.{1} n) ↔
      ∀ P : ModularRankModel.{1} n, ∃ i, IsBraidedEquivalent ℂ (C i) P.carrier) := by
  let : Finite (BraidedClasses.{1} n) := finite_braided_quotient_of_rank_le (n := n)
    (fun P : ModularRankModel.{1} n => P.carrier)
    (fun P => ((Nat.card_congr P.numbering.symm).trans (Nat.card_fin _)).le)
  have a := card_of_complete_invariant (LinearBraidedEquivalence.familySetoid ℂ C)
    (fun i => braidedClassOf (h i) (rank i))
    (fun i j => (isBraidedEquivalent_iff_nonempty ℂ (C i) (C j)).symm.trans
      (braidedClassOf_eq_iff _ _ _ _).symm)
  refine ⟨a.1,a.2.trans ?_⟩
  rw [Function.Surjective,Quotient.forall]
  refine forall_congr' fun P => exists_congr fun i => ?_
  rw [← braidedClassOf_model P,braidedClassOf_eq_iff]

end CatLib.ModularRankModel
