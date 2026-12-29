/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:34:06 +08:00
-/
module

public import CatLib.Classification.Modular.MatrixCriteria
public import CatLib.Classification.RankFive.Modular.LevelFourMatrices
public import CatLib.Classification.RankFive.Modular.AdjointMatrices

/-! # Testing joint modular matrices on five labels

Primality follows from the rank. The small-rank fusion theorem reduces
the necessary matrix tests to pointed, SU(2) at level four, even SU(2)
at level nine, and adjoint SU(3) at level four. In the converse
direction each numerical certificate supplies a categorical model.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum
open CategoryTheory FusionCenter ModularData
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {I : Type*} {u : I} {S : Matrix I I ℂ} {T : I → ℂ}

/-- A complete numerical characterization. The test is invariant under a
simultaneous relabeling of the two matrices, including the vacuum. -/
theorem jointRealizable_rankFive_iff [Fintype I] (hc : Fintype.card I = 5) :
    JointRealizable u S T ↔
      PointedRows u S T ∨
      ∃ e : Fin 5 ≃ I, e 0 = u ∧
        (LevelFourEntries e S T ∨ EvenEntries 9 e S T (T (e 1) ^ 6) ∨ AdjointThreeEntries e S T) := by
  classical
  constructor
  · rintro ⟨C,c,b,r,f,hm,hu,hs,ht⟩
    let := Fintype.ofEquiv I f
    have card : Fintype.card (SimpleClass C) = 5 := (Fintype.card_congr f).symm.trans hc
    have prime := RibbonStructure.isPrimeModular_of_prime_rank hm
      (by rw [Nat.card_eq_fintype_card,card]; decide)
    obtain ⟨γ,root⟩ := IsAlgClosed.exists_pow_nat_eq (multiplicativeCentralCharge r)
      (by decide : 0 < 3)
    have h := congruenceData r hm root
    have hp := ((r.isPrimeModular_iff (k := ℂ)).mp prime).2
    rcases IsCongruenceData.forall_or_exists_or_forall_isInvertibleLabel (categoryRule ℂ C)
        (fusionDualClass ℂ) (fusionUnitClass ℂ) with all | ⟨g,x,hg,hgi,hx⟩ | core
    · exact .inl (pointed_rows_of_dimensions r f hu hs ⟨C,c,b,r,f,hm,hu,hs,ht⟩
        (fun i => h.dim_sq_of_invertible (all i)))
    · obtain ⟨e,eu,tab⟩ := number_table f hu (SlTwo.table_laws 4)
        (h.fusionRuleEquiv_su2Rule_four_of_mixed hp card hgi hg hx)
      exact .inr ⟨e,eu,.inl (LevelFourEntries.of_table r f tab hs ht)⟩
    · rcases h.fusionRuleEquiv_psu2Rule_four_or_psu3FourRule card core with h₉|h₃
      · have hn := h₉.trans (FusionTable.relabels_reindex _ (evenLabels 4))
        obtain ⟨e,eu,a⟩ := even_entries_of_relabels (k := 9) r f hu hs ht
          (by decide) (by decide) hn
        exact .inr ⟨e,eu,.inr (.inl a)⟩
      · have hn := h₃.trans (FusionTable.relabels_reindex _ adjointLabels)
        obtain ⟨e,eu,tab⟩ := number_table f hu AdjointThreeFour.laws hn
        exact .inr ⟨e,eu,.inr (.inr (AdjointThreeEntries.of_table r f tab hs ht))⟩
  · rintro (p | ⟨e,rfl,h|h|h⟩)
    · exact (jointRealizable_pointed_iff_rows.mpr p).1
    · exact h.realizes.1
    · exact (h.realizes (by decide)).1
    · exact h.realizes.1

end CatLib.ModularDatum
