/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:55:48 +08:00
-/
module

public import CatLib.Classification.RankFive.RankFourCondensation
public import CatLib.Classification.RankFour.BraidedAutomorphism
public import CatLib.Classification.RankFour.Classification
public import CatLib.Models.RankFour.PerronRows

/-! # Fusion rules of a transparent quotient of rank four

A rank-five equivariantization by a group of order two forces a
nontrivial permutation of the four simple classes. Braidedness leaves
five possible rows, of which only the Fibonacci square is nonintegral.
The conclusion is necessary and makes no assertion about which actions
realize the integral rows.
-/

@[expose] public section
namespace CatLib.RankFive
open CategoryTheory CategoricalGroupAction Deequivariantization RankFour
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    (rank : Fintype.card (SimpleClass C) = 5)
    {G : Type} [Group G] [Fintype G] (F : FDRep ℂ G ⥤ C)
    [F.Braided] [F.Additive] [F.Linear ℂ] [F.Full] [F.Faithful]
    (tr : ∀ V X, Centralizes X (F.obj V))
    (size : Nat.card G = 2)
    (four : letI := RightModules.fusion ℂ (algebra F).X (functionAlgebra_connectedEtale F)
            Nat.card (SimpleClass (Modules F)) = 4)

include rank tr size four

/-- The quotient belongs to one of two pointed rows, the representation
ring of the dihedral group of order ten or of A₄, or the Fibonacci square. -/
theorem models_of_transparent_two_rank_four :
    letI := RightModules.fusion ℂ (algebra F).X (functionAlgebra_connectedEtale F)
    ∃! m : RankFour.Model, m.Represents (Modules F) ∧
      (m = .kleinFour ∨ m = .cyclicFour ∨ m = .repD10 ∨ m = .repA4 ∨ m = .fibonacciSquared) := by
  let := braidedFusion F tr
  let := quotientBraided F tr
  obtain ⟨a,t,b,e,l,m,_⟩ := recovered F tr
  have order : Fintype.card G = 2 := Nat.card_eq_fintype_card.symm.trans size
  have strict : Nat.card (SimpleClass C) < Fintype.card G * Nat.card (SimpleClass (Modules F)) := by
    rw [Nat.card_eq_fintype_card,rank,order,show Nat.card (SimpleClass (Modules F)) = 4 from four]
    decide
  obtain ⟨g,x,moved⟩ := EquivariantObject.moved_of_rank_lt e (by omega) strict
  let := IsBraidedGroupAction.braidedFunctor (C := Modules F) g
  obtain ⟨M,rep,unique⟩ := classification_of_rank_four (C := Modules F) four
  exact ⟨M,⟨rep,RankFour.Model.of_moved_braided (act (Modules F) g) rep moved⟩,fun v hv => unique v hv.1⟩

/-- A nonintegral quotient has Fibonacci-square multiplication. -/
theorem fibonacci_of_nonintegral_quotient
    (ni : letI := RightModules.fusion ℂ (algebra F).X (functionAlgebra_connectedEtale F)
          ¬ IsIntegralFusion (C := Modules F) ℂ) :
    letI := RightModules.fusion ℂ (algebra F).X (functionAlgebra_connectedEtale F)
    RankFour.Model.fibonacciSquared.Represents (Modules F) := by
  let := RightModules.fusion ℂ (algebra F).X (functionAlgebra_connectedEtale F)
  obtain ⟨m,⟨rep,rows⟩,_⟩ := models_of_transparent_two_rank_four rank F tr size four
  by_cases eq : m = .fibonacciSquared
  · exact eq ▸ rep
  exact (ni (RankFour.Model.integral_of_four_rows rep (by tauto))).elim

end CatLib.RankFive
