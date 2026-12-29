/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:03:52 +08:00
-/
module

public import CatLib.Classification.RankFour.Braiding.Center
public import CatLib.FusionCategory.Witt.Positive
public import CatLib.FusionCategory.Grothendieck.RealizationClasses

/-!
# Positive braided realizations up to Galois conjugacy

Conjugating the scalar action preserves the multiplication table, the
braiding and the numbering. Outside the Fibonacci square, the rank-four
dimension dichotomy therefore lets us test braidings using positive
ribbon dimensions.
-/

@[expose] public section
namespace CatLib.RankFour.Model
open CategoryTheory FusionTable FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
universe u v

theorem positive_realization_of_braiding {C : Type u} [Category.{v} C]
    [FusionCategory ℂ C] [BraidedCategory C] (m : Model)
    (e : Fin 4 ≃ SimpleClass C) (h : categoryTable ℂ e = m.table) (nf : m ≠ .fibonacciSquared) :
    ∃ P : RibbonRealization.{u,v} ℂ m.table_laws,
      ∀ i, ribbonSimpleDimension P.ribbon i = (fusionFPDim ℂ i.rep : ℂ) := by
  let := Fintype.ofEquiv _ e
  have rank : Nat.card (SimpleClass C) = 4 := by
    rw [Nat.card_eq_fintype_card,← Fintype.card_congr e,Fintype.card_fin]
  obtain ⟨σ,pu⟩ := (galois_dichotomy_of_rank_four rank (simpleDoubleDualIso ℂ)).resolve_right
    (fun t => nf <| eq_of_table_isomorphic (by
      have f := (fibonacciSquared.represents_iff e).mp t.2.1
      rw [h] at f
      exact f.symm))
  have mult (i j k : Fin 4) := conjugate_fusionMultiplicity σ.toRingEquiv
    (e i).rep (e j).rep (e k).rep
  let := FusionCategory.conjugate (C := C) σ.toRingEquiv
  let := BraidedFusionCategory.ofExisting ℂ C
  have eq : categoryTable ℂ e = m.table := by
    rw [← h]
    funext i j k
    exact mult i j k
  obtain ⟨r,pos⟩ := pseudoUnitary_iff_positiveRibbon.mp pu
  exact ⟨RibbonRealization.ofTable ℂ m.table_laws C e eq r,pos⟩

end CatLib.RankFour.Model
