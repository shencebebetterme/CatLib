/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:14:42 +08:00
-/
module

public import CatLib.FusionCategory.Composition.Centralizer
public import CatLib.FusionCategory.Grading.PerfectTower

/-! # Composition steps from graded extensions -/

@[expose] public section
noncomputable section
namespace CatLib.FusionSeries
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open FusionCenter FusionGrading
attribute [local instance] neutralFusionCategory centerRigid FusionCategory.center
  neutralCarriersFusion ClosedSimpleClasses.fusionCategory Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 90000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C D : Type (u+1)} [Category.{u} C] [FusionCategory k C]
  [Category.{u} D] [FusionCategory k D]
  {G : Type u} [Group G] [Fintype G]

theorem extension [Fintype (SimpleClass C)] [IsSimpleGroup G]
    (γ : FusionGrading k C G) (hf : γ.IsFaithful) :
    Step (Witt.center k C) (factor G) (Witt.center k (γ.Component 1)) := by
  let I : LinearBraidedEmbedding k γ.neutralCarriers.FullSubcategory (Center C) :=
    { F := γ.neutralCarriers.ι, ff := γ.neutralCarriers.fullyFaithfulι }
  let p : LinearBraidedEmbedding k (FDRep k G) γ.neutralCarriers.FullSubcategory :=
    { F := γ.neutralRepresentation, ff := γ.neutralRepresentationFullyFaithful hf }
  exact step_of_centralizer (X := Witt.center k C) (Y := Witt.center k (γ.Component 1))
    I p γ.neutralCarriers_essImage_iff_centralizes (γ.neutralCenterEquivalence hf)

open Subgroup in
omit [CharZero k] in
theorem simple_grading [Fintype (SimpleClass C)] [Nontrivial G]
    (γ : FusionGrading k C G) (hf : γ.IsFaithful) :
    ∃ (L : Type u) (_ : Group L) (_ : Fintype L) (_ : IsSimpleGroup L)
      (δ : FusionGrading k C L), δ.IsFaithful := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases ex : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤
    · obtain ⟨N,hN,nb,nt⟩ := ex
      have lt : Nat.card (G ⧸ N) < n := by
        rw [← hn, ← N.index_eq_card, ← N.index_mul_card]
        exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero index_ne_zero_of_finite)
          (Finite.one_lt_card_iff_nontrivial.mpr ((N.nontrivial_iff_ne_bot).mpr nb))
      let : Nontrivial (G ⧸ N) := Finite.one_lt_card_iff_nontrivial.mp
        (by rw [← N.index_eq_card]; exact one_lt_index_of_ne_top nt)
      let f := QuotientGroup.mk' N
      let δ : FusionGrading k C (G ⧸ N) :=
        { degree := fun i => f (γ.degree i)
          mul_degree := fun i j l h => by rw [γ.mul_degree _ _ _ h,map_mul] }
      exact ih _ lt δ ((QuotientGroup.mk'_surjective N).comp hf) rfl
    · let simple : IsSimpleGroup G := ⟨fun S h => by
        by_contra! bad
        exact ex ⟨S,h,bad.1,bad.2⟩⟩
      exact ⟨G,inferInstance,inferInstance,simple,γ,hf⟩

end CatLib.FusionSeries
