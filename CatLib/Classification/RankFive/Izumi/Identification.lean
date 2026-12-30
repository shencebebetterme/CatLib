/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:57:11 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Equivalence
public import CatLib.Classification.RankFour.IzumiXu.Recognition

/-! # Recognition and recovery for rank-five reflection categories

The abstract tensor class of the equivariantization determines the
underlying near-group category. Conversely a tensor equivalence downstairs
lifts as soon as the two equivariantizations have rank five.
-/

@[expose] public section
namespace CatLib.RankFive.Izumi
open CategoryTheory CyclicTwo CategoricalGroupAction TensorCategory
open IzumiXu IzumiXu.Action
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

local notation "T" => RankFive.table Model.izumiEquivariantization

section
variable {D D' : Type*} [Category* D] [Category* D'] [FusionCategory ℂ D] [FusionCategory ℂ D']
    [CategoricalGroupAction Two D] [TensorGroupAction ℂ Two D]
    [CategoricalGroupAction Two D'] [TensorGroupAction ℂ Two D']
    {e : Fin 5 ≃ SimpleClass (EquivariantObject Two D')} (h : categoryTable ℂ e = T)
include h

/-- Among all two-element equivariantizations the only extra condition
for lifting equivalence to a reflection model is the rank of the source. -/
theorem equivariantization_iff :
    IsTensorEquivalent ℂ (EquivariantObject Two D) (EquivariantObject Two D') ↔
      IsTensorEquivalent ℂ D D' ∧ Nat.card (SimpleClass (EquivariantObject Two D)) = 5 := by
  constructor
  · intro u
    obtain ⟨F,_,_,_⟩ := (isTensorEquivalent_iff ℂ _ _).mp u
    exact ⟨recover_equivalence h u,(Nat.card_congr (SimpleClass.equivOfEquivalence F)).trans
      ((Nat.card_congr e).symm.trans (Nat.card_fin _))⟩
  rintro ⟨u,n⟩
  obtain ⟨f,hf,t⟩ := recovered h
  obtain ⟨F,m,a,l⟩ := (isTensorEquivalent_iff ℂ _ _).mp u.symm
  have p := (categoryTable_of_equivalence (k := ℂ) F f).trans hf
  obtain ⟨σ,s⟩ := Classification.recognize .six f hf
  exact ((equivariant_fixed σ (u.trans s) (acts_by_dual p n)).trans
    (equivariant_fixed σ s t).symm).equivariantization

end

/-- Unmarked tensor recognition, with uniqueness of both Galois choices. -/
theorem fixed_unique {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = T) :
    ∃! b : Bool × Bool, IsTensorEquivalent ℂ (Action.Fixed (Galois.automorphism .six b)) C := by
  obtain ⟨D,c,d,a,t,f,hf,p,u⟩ := tensor_reduction h
  obtain ⟨b,hb,hc⟩ := Classification.exists_unique .six f hf
  refine ⟨b,(u.trans (equivariant_fixed _ hb.symm p).equivariantization).symm,?_⟩
  intro b' w
  obtain ⟨F,m,j,l⟩ := (isTensorEquivalent_iff ℂ _ _).mp u
  exact hc b' (recover_equivalence ((categoryTable_of_equivalence (k := ℂ) F e).trans h)
    (w.trans u))

end CatLib.RankFive.Izumi
