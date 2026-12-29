/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:24:29 +08:00
-/
module

public import CatLib.Classification.RankFour.Braiding.Obstructions
public import CatLib.Classification.RankFour.Classification
public import CatLib.Classification.RankFour.FibonacciSquareModels
public import CatLib.Classification.RankFour.FibonacciTimesC2Classes
public import CatLib.Classification.RankTwo.FibonacciRepresentatives
public import CatLib.Models.RankFour.GroupRepresentations
public import CatLib.Modular.Transitive.EvenModel

/-! # Braided realizability of the fifteen rank-four fusion rules

Exactly eight rules admit braided realizations. We exhibit a ribbon
realization of each, retaining the based-ring identification. The positive
direction is an existence statement for a row of the catalogue. It does
not assert that every categorification of that row has a braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory FusionTable SlTwo SlTwo.SU2 LowRankPointed
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

namespace Model

/-- Equip the ordinary even sector with the catalogue numbering. -/
def adjointRibbon (m : Model) (k : ℕ) (p : Fin 4 ≃ Fin (k / 2 + 1))
    (h : m.table = (evenTable k).restrict p.toEmbedding) :
    RibbonRealization.{1,0} ℂ m.table_laws :=
  .ofTable ℂ _ (EvenPart k) (p.trans (evenLabels k))
    (by rw [h,← even_categoryTable]; rfl) (Transitive.evenRibbon k)

/-- An explicit ribbon realization for every allowed row. The two
integral nonpointed rows are symmetric representation categories. -/
def ribbonExample (m : Model) (h : m.braidAllowed = true) :
    RibbonRealization.{1,0} ℂ m.table_laws := by
  cases m
  case kleinFour => exact Shape.kleinFour.ribbonModel ⟨0,0⟩
  case fibonacciTimesC2 =>
    exact FibonacciTimesC2.ribbonProduct (Fibonacci.standardModel,Shape.cyclicTwo.ribbonModel ⟨0,0⟩)
  case repD10 => exact repD10_ribbon
  case adjointSU2Level6 =>
    exact adjointRibbon _ 6 levelSixEvenLabels levelSixEven_table
  case fibonacciSquared =>
    exact Fibonacci.Square.product Fibonacci.standardModel Fibonacci.standardModel
  case adjointSU2Level7 =>
    exact adjointRibbon _ 7 levelSevenEvenLabels levelSevenEven_table
  case cyclicFour => exact Shape.cyclicFour.ribbonModel ⟨0,0⟩
  case repA4 => exact repA4_ribbon
  all_goals contradiction

/-- The rank-four rows supporting at least one braiding. -/
theorem braided_realization_iff (m : Model) :
    Nonempty (BraidedRealization.{1,0} ℂ m.table_laws) ↔ m.braidAllowed = true :=
  ⟨fun ⟨P⟩ => m.braidAllowed_of_realization P,fun h => ⟨(m.ribbonExample h).toBraidedRealization⟩⟩

/-- The same list is exact for ribbon realizations. -/
theorem ribbon_realization_iff (m : Model) :
    Nonempty (RibbonRealization.{1,0} ℂ m.table_laws) ↔ m.braidAllowed = true :=
  ⟨fun ⟨P⟩ => m.braidAllowed_of_realization P.toBraidedRealization,
    fun h => ⟨m.ribbonExample h⟩⟩

/-- A formulation directly in terms of the based Grothendieck ring. -/
theorem braided_represents_iff (m : Model) :
    (∃ (C : Type 1) (_ : Category.{0} C) (_ : FusionCategory ℂ C),
      Nonempty (BraidedCategory C) ∧ m.Represents C) ↔ m.braidAllowed = true := by
  constructor
  · rintro ⟨C,c,f,⟨b⟩,h⟩
    exact braidAllowed_of_represents h
  · intro h
    let P := m.ribbonExample h
    exact ⟨P.C,P.category,P.fusion,⟨P.braiding⟩,⟨P.identification⟩⟩

end Model

/-- A braided fusion category of rank four occurs in a unique one of
the eight allowed rows, in arbitrary object and morphism universes. -/
theorem braided_classification_of_rank_four {C : Type*} [Category* C]
    [FusionCategory ℂ C] [BraidedCategory C] (rank : Nat.card (SimpleClass C) = 4) :
    ∃! m : {m : Model // m.braidAllowed}, m.val.Represents C := by
  obtain ⟨m,h,unique⟩ := classification_of_rank_four rank
  exact ⟨⟨m,Model.braidAllowed_of_represents h⟩,h,fun n hn => Subtype.ext (unique n.val hn)⟩

end CatLib.RankFour
