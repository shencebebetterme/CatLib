/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:07:43 +08:00
-/
module

public import CatLib.Classification.SmallRankPerronCounts
public import CatLib.Classification.RankFour.Counts
public import CatLib.Classification.RankFour.FibonacciSquarePerron
public import CatLib.Classification.RankFour.PseudoUnitary
public import CatLib.Classification.RankFive.Sphericality
public import CatLib.FusionCategory.Dimension.DimensionOne

/-!
# The unique tensor class through rank five without a pseudo-unitary conjugate

The exceptional class is the mixed Fibonacci and Yang–Lee product. Its
fusion ring is the Fibonacci square, but its intrinsic dimension is five.
The categorical and numerical criteria apply to unmarked fusion
categories without a choice of braiding or pivot.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory TensorCategory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
universe u v
variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- A complex-linear structure in the Galois orbit has intrinsic
dimension equal to its global Frobenius–Perron dimension. -/
def HasPseudoUnitaryConjugate (D : Type*) [Category* D] [FusionCategory ℂ D] : Prop :=
  ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
    letI := FusionCategory.conjugate (C := D) σ.toRingEquiv
    IsPseudoUnitary D

theorem hasPseudoUnitaryConjugate_iff :
    HasPseudoUnitaryConjugate C ↔ ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
      σ (globalDim ℂ C) = (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
  apply exists_congr
  intro σ
  have e := conjugate_globalDim (C := C) σ.toRingEquiv
  let := FusionCategory.conjugate (C := C) σ.toRingEquiv
  rw [isPseudoUnitary_iff_globalDim,e]
  rfl

private theorem sqrt_five_sq : (Real.sqrt 5 : ℂ)^2 = 5 := by
  rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

namespace HasPseudoUnitaryConjugate

theorem of_weak (h : IsWeaklyIntegralFusion (C := C) ℂ) :
    HasPseudoUnitaryConjugate C := by
  let := SimpleClass.fintype ℂ C
  exact hasPseudoUnitaryConjugate_iff.mpr
    ⟨1,(isPseudoUnitary_iff_globalDim C).mp (IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral h)⟩

theorem of_rank_two (rank : Nat.card (SimpleClass C) = 2) :
    HasPseudoUnitaryConjugate C := by
  obtain ⟨i,⟨M⟩⟩ := (RankTwo.rank_iff_supported ⟨C⟩).mp rank
  fin_cases i
  · let P : Realization ℂ (RankTwo.table_laws 0) := ⟨C,M⟩
    apply of_weak
    refine ⟨2,?_⟩
    change fusionGlobalFPDim (C := P.C) ℂ = _
    rw [P.globalFPDim,RankTwo.table_globalFPDim]
    norm_num
  let P : Realization ℂ (RankTwo.table_laws 1) := ⟨C,M⟩
  let N : Fibonacci.Numbering C := .ofTable P.labels P.table_eq
  rw [hasPseudoUnitaryConjugate_iff,N.globalFPDim]
  rcases N.globalDim_cases with eq|eq
  · exact ⟨1,eq⟩
  obtain ⟨σ,flip,_⟩ := Fibonacci.Split.root_exchange (b := ((Real.sqrt 5 : ℂ)-1)/2)
    (by linear_combination sqrt_five_sq / 4)
  exact ⟨σ,by rw [eq,map_div₀,map_sub,map_ofNat,map_ofNat,flip,sub_neg_eq_add]⟩

theorem of_rank_le_three (rank : Nat.card (SimpleClass C) ≤ 3) :
    HasPseudoUnitaryConjugate C := by
  by_cases three : Nat.card (SimpleClass C) = 3
  · obtain ⟨m,⟨M⟩⟩ := (RankThree.rank_iff_supported ⟨C⟩).mp three
    let P : Realization ℂ (RankThree.table_laws m) := ⟨C,M⟩
    exact RankThree.pseudoUnitary_conjugate P
  by_cases two : Nat.card (SimpleClass C) = 2
  · exact of_rank_two two
  let := SimpleClass.fintype ℂ C
  let := Fintype.card_le_one_iff_subsingleton.mp
    (show Fintype.card (SimpleClass C) ≤ 1 by rw [← Nat.card_eq_fintype_card]; omega)
  apply of_weak
  refine ⟨1,?_⟩
  rw [Int.cast_one,fusionGlobalFPDim_eq_one_iff_unitClass]
  exact fun _ => Subsingleton.elim _ _

end HasPseudoUnitaryConjugate

open RankFour.ModelDimension in
theorem RankFour.globalFPDim_ne_five (rank : Nat.card (SimpleClass C) = 4) :
    (fusionGlobalFPDim (C := C) ℂ : ℂ) ≠ 5 := by
  obtain ⟨m,w⟩ := (rank_iff_supported ⟨C⟩).mp rank
  rw [(show m.Represents C from w).globalFPDim_eq]
  intro e
  have root := principal_perron m
  rw [e] at root
  cases m <;>
    simp only [principal,quadratic,linear,map_add,map_sub,map_neg,map_pow,map_mul,
      Polynomial.aeval_C,Polynomial.aeval_X] at root <;> norm_num at root

private theorem no_conjugate_of_dim_five (rank : Nat.card (SimpleClass C) = 4)
    (d : globalDim ℂ C = 5) : ¬ HasPseudoUnitaryConjugate C := by
  intro yes
  obtain ⟨σ,e⟩ := hasPseudoUnitaryConjugate_iff.mp yes
  rw [d,map_ofNat] at e
  exact RankFour.globalFPDim_ne_five rank e.symm

private theorem square_rank (h : RankFour.Model.fibonacciSquared.Represents C) :
    Nat.card (SimpleClass C) = 4 :=
  (show Realization ℂ RankFour.Model.fibonacciSquared.table_laws from ⟨C,h.some⟩).rank

/-- The only exception is the mixed Fibonacci square. The table and
intrinsic dimension jointly identify its tensor equivalence class. -/
theorem no_pseudoUnitary_conjugate_iff_of_rank_le_five
    (rank : Nat.card (SimpleClass C) ≤ 5) :
    ¬ HasPseudoUnitaryConjugate C ↔
      RankFour.Model.fibonacciSquared.Represents C ∧ globalDim ℂ C = 5 := by
  constructor
  · intro no
    by_cases five : Nat.card (SimpleClass C) = 5
    · exact (no (RankFive.spherical_and_pseudoUnitary five).2).elim
    by_cases four : Nat.card (SimpleClass C) = 4
    · let := SimpleClass.fintype ℂ C
      obtain ⟨d,h,_⟩ := (RankFour.galois_dichotomy_of_rank_four four
        (FusionCenter.simpleDoubleDualIso ℂ)).resolve_left no
      exact ⟨h,(FusionCategory.intrinsicDim_eq ℂ C (FusionCenter.simpleDoubleDualIso ℂ)).trans d⟩
    exact (no (HasPseudoUnitaryConjugate.of_rank_le_three (by omega))).elim
  · rintro ⟨h,d⟩
    exact no_conjugate_of_dim_five (square_rank h) d

/-- A numerical criterion independent of the chosen table. -/
theorem no_pseudoUnitary_conjugate_iff_rank_and_dimension
    (rank : Nat.card (SimpleClass C) ≤ 5) :
    ¬ HasPseudoUnitaryConjugate C ↔
      Nat.card (SimpleClass C) = 4 ∧ globalDim ℂ C = 5 := by
  refine ⟨fun no => ?_, fun h => no_conjugate_of_dim_five h.1 h.2⟩
  obtain ⟨h,d⟩ := (no_pseudoUnitary_conjugate_iff_of_rank_le_five rank).mp no
  exact ⟨square_rank h,d⟩

namespace Fibonacci.Square

theorem mixed_no_pseudoUnitary_conjugate : ¬ HasPseudoUnitaryConjugate mixedModel.C :=
  no_conjugate_of_dim_five mixedModel.toRealization.rank mixed_globalDim

end Fibonacci.Square

/-- Resizing the mixed product gives the exceptional class in every
pair of object and morphism universes. -/
theorem RankFour.exists_no_pseudoUnitary_conjugate :
    ∃ R : Realization.{u,v} ℂ Model.fibonacciSquared.table_laws,
      ¬ HasPseudoUnitaryConjugate R.C := by
  let P := Fibonacci.Square.mixedModel.toRealization
  let R := Realization.resize.{u,v} P
  exact ⟨R,no_conjugate_of_dim_five R.rank
    ((Realization.resize_equivalent.{u,v} P).globalDim_eq.trans Fibonacci.Square.mixed_globalDim)⟩

/-- A categorical characterization by the concrete Deligne product. -/
theorem no_pseudoUnitary_conjugate_iff_mixed (rank : Nat.card (SimpleClass C) ≤ 5) :
    ¬ HasPseudoUnitaryConjugate C ↔ IsTensorEquivalent ℂ C Fibonacci.Square.mixedModel.C := by
  have four := Fibonacci.Square.mixedModel.toRealization.rank
  refine ⟨fun no => ?_, ?_⟩
  · obtain ⟨p,d⟩ := (no_pseudoUnitary_conjugate_iff_of_rank_le_five rank).mp no
    let := SimpleClass.fintype ℂ C
    obtain ⟨P⟩ := Fibonacci.SquareFactors.of_model p
    exact P.mixed_iff.mpr d
  intro e
  obtain ⟨E,_,_,_⟩ := (isTensorEquivalent_iff _ _ _).mp e
  exact no_conjugate_of_dim_five
    ((Nat.card_congr (SimpleClass.equivOfEquivalence E)).trans four)
    (e.globalDim_eq.trans Fibonacci.Square.mixed_globalDim)

theorem tensor_equivalent_of_no_pseudoUnitary_conjugate
    {D : Type*} [Category* D] [FusionCategory ℂ D]
    (rank : Nat.card (SimpleClass C) ≤ 5) (rank' : Nat.card (SimpleClass D) ≤ 5)
    (no : ¬ HasPseudoUnitaryConjugate C) (no' : ¬ HasPseudoUnitaryConjugate D) :
    IsTensorEquivalent ℂ C D := by
  exact ((no_pseudoUnitary_conjugate_iff_mixed rank).mp no).trans
    ((no_pseudoUnitary_conjugate_iff_mixed rank').mp no').symm

namespace LowRankRules

/-- The exceptional family is defined on the original categories,
independently of the labeling of their simple objects. -/
def exceptional (P : FusionModel.{u,v} ℂ) : Prop :=
  Nat.card (SimpleClass P.carrier) ≤ 5 ∧ ¬ HasPseudoUnitaryConjugate P.carrier

theorem exceptional_count :
    Nat.card (Quotient (FusionModel.tensorRelation.{u,v} exceptional)) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  constructor
  · constructor
    intro x y
    obtain ⟨X,rfl⟩ := Quotient.exists_rep x
    obtain ⟨Y,rfl⟩ := Quotient.exists_rep y
    apply Quotient.sound
    exact (tensorFamilySetoid_iff ℂ (fun P : Subtype exceptional => P.val.carrier) X Y).mpr
      (tensor_equivalent_of_no_pseudoUnitary_conjugate
        X.property.1 Y.property.1 X.property.2 Y.property.2)
  · obtain ⟨R,no⟩ := RankFour.exists_no_pseudoUnitary_conjugate.{u,v}
    exact ⟨Quotient.mk _ ⟨⟨R.C⟩,R.rank.trans_le (by decide),no⟩⟩

end LowRankRules
end CatLib
