/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:51:09 +08:00
-/
module

public import CatLib.Classification.SmallRankCounts
public import CatLib.FusionRing.RankTwo.Dimensions
public import CatLib.Classification.RankTwo.FibonacciRepresentatives
public import CatLib.Classification.RankOneCounts
public import CatLib.Models.RankThree.Realizations
public import CatLib.Classification.RankThree.Consequences
public import CatLib.Classification.PseudoUnitaryCounts
public import CatLib.FusionCategory.Dimension.IntrinsicBasic
public import CatLib.FusionCategory.Dimension.Casimir

/-! # Pseudo-unitary tensor categories in ranks one, two and three

The integer-dimensional rules require no change of scalars. The two
irrational rank-three rules are separated by the degree of their
global Frobenius–Perron dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionTable FusionCenter IntrinsicSphericalization
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096

universe u v

/-- Tensor classes of pseudo-unitary fusion categories at a fixed rank. -/
def FusionModel.pseudoUnitaryRankCount (n : ℕ) : ℕ :=
  FusionModel.pseudoUnitaryCount.{u,v} (fun P => Nat.card (SimpleClass P.carrier) = n)

namespace RankOne

open SlTwo

theorem perronCount_unit : Realization.pseudoUnitaryCount (entry ()).laws = 1 := by
  have eq : (evenTable 1).globalFPDim = (1:ℕ) := by
    unfold FusionTable.globalFPDim
    rw [Fin.sum_univ_one,evenTable_fpDim,show evenWeight 1 0 = 0 from rfl,qdim_zero,
      one_pow,Nat.cast_one]
  exact (Realization.tensor_count_nat (h := evenTable_laws 1) eq).symm.trans
    (congrArg Prod.fst entry_counts)

theorem perron_count : FusionModel.pseudoUnitaryRankCount.{u,v} 1 = 1 := by
  rw [FusionModel.pseudoUnitaryRankCount,Entry.pseudoUnitaryCount_eq_sum entry entries_separated
    rank_iff_supported]
  simpa using perronCount_unit

end RankOne

namespace RankTwo

theorem perronCount_fibonacci : Realization.pseudoUnitaryCount (table_laws 1) = 1 :=
  Realization.pseudoUnitaryCount_eq_one Fibonacci.standardModel.toRealization fun P =>
    (Fibonacci.numbering P).pseudoUnitary_iff

theorem perronCount_cyclic : Realization.pseudoUnitaryCount (table_laws 0) = 2 := by
  exact (Realization.tensor_count_nat (h := table_laws 0) (a := 2)
    (by rw [table_globalFPDim]; norm_num)).symm.trans
      (congrArg Prod.fst (LowRankModular.counts_of_prime_rule .cyclicTwo))

theorem perron_count : FusionModel.pseudoUnitaryRankCount.{u,v} 2 = 3 := by
  rw [FusionModel.pseudoUnitaryRankCount,Entry.pseudoUnitaryCount_eq_sum (LowRankModular.rows 2)
    (LowRankModular.separated (by decide) (by decide)) rank_iff_supported]
  change (∑ i : Fin 2, Realization.pseudoUnitaryCount (LowRankModular.rows 2 i).laws) = _
  rw [Fin.sum_univ_two]
  exact congrArg₂ Nat.add perronCount_cyclic perronCount_fibonacci

end RankTwo


namespace RankThree

theorem pseudoUnitary_conjugate {m : Model} (P : FusionTable.Realization ℂ (table_laws m)) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, IsPseudoUnitary (P.conjugate σ.toRingEquiv).C := by
  let := Fintype.ofEquiv _ P.labels
  have rank : Fintype.card (SimpleClass P.C) = 3 := by simpa using (Fintype.card_congr P.labels).symm
  by_cases weak : IsWeaklyIntegralFusion (C := P.C) ℂ
  · exact ⟨1,(P.pseudoUnitary_conjugate_iff 1).mpr
      (P.pseudoUnitary_iff.mp (pseudoUnitary_of_weaklyIntegral weak))⟩
  obtain ⟨e,unit,tab⟩ := model_numbering P.identification
  have irr := mt (rational_globalFPDim_iff_weaklyIntegral rank).mp weak
  obtain ⟨p,sp⟩ := category_admits_spherical rank
  rcases category_normal_form e unit with t|⟨X,t⟩
  · apply (weak ?_).elim
    exact (weaklyIntegral_classification_iff e unit).mpr (.inl ⟨Equiv.refl _,by rw [t];intro i j k; rfl⟩)
  obtain ⟨σ,s⟩ := conjugate_spherical_to_FP p sp X e unit t irr
  refine ⟨σ.toRatAlgEquiv,(P.pseudoUnitary_conjugate_iff σ.toRatAlgEquiv).mpr ?_⟩
  change σ (TensorCategory.globalDim ℂ P.C) = _
  conv_rhs => rw [← tab, t, X.dimension_character.globalFPDim_eq, Complex.ofReal_sum]
  rw [FusionCategory.intrinsicDim_eq ℂ P.C (simpleDoubleDualIso ℂ),intrinsic_eq_spherical _ p sp,
    ← e.sum_comp, map_sum]
  simp only [map_pow,s,Complex.ofReal_pow]

def perronCounts : Model → ℕ
  | .pointed => 3
  | .ising => 2
  | .repS3 => 3
  | .evenE6 => 2
  | .evenSU2Five => 1

theorem perronCount_eq (m : Model) :
    FusionTable.Realization.pseudoUnitaryCount (table_laws m) = perronCounts m := by
  have count (i : Model) := congrArg Prod.fst (counts_of_rule i)
  cases m
  case pointed =>
    exact (FusionTable.Realization.tensor_count_nat (a := 3)
      (by norm_num; exact pointed_globalFPDim)).symm.trans (count .pointed)
  case ising =>
    exact (FusionTable.Realization.tensor_count_nat (a := 4)
      (by norm_num; exact ising_globalFPDim)).symm.trans (count .ising)
  case repS3 =>
    exact (FusionTable.Realization.tensor_count_nat (a := 6)
      (by norm_num; exact repS3_globalFPDim)).symm.trans (count .repS3)
  case evenE6 =>
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    have eq : 4 = 2 * FusionTable.Realization.pseudoUnitaryCount (table_laws .evenE6) :=
      (count .evenE6).symm.trans
        (FusionTable.Realization.tensor_count_quadratic (h := table_laws .evenE6)
          (pseudoUnitary_conjugate (m := .evenE6))
          6 2 3 (by norm_num; exact evenE6_globalFPDim) 5 (by decide +kernel))
    change _ = 2
    omega
  case evenSU2Five =>
    let P := realization .evenSU2Five
    have prime : Nat.Prime (entry .evenSU2Five).counts.1 := by rw [count];decide
    refine FusionTable.Realization.pseudoUnitaryCount_one_of_prime P pseudoUnitary_conjugate ?_ prime
    rintro ⟨z,eq⟩
    rw [P.globalFPDim] at eq
    have bound : 9 < (z : ℝ) ∧ (z : ℝ) < 47/5 := eq ▸ evenSU2Five_globalFPDim_bounds
    have lo : (9 : ℤ) < z := by exact_mod_cast bound.1
    have hi : z < 10 := by exact_mod_cast (show (z:ℝ) < 10 by linarith [bound.2])
    omega

theorem perron_count : FusionModel.pseudoUnitaryRankCount.{u,v} 3 = 11 := by
  rw [FusionModel.pseudoUnitaryRankCount,
    Entry.pseudoUnitaryCount_eq_sum entry entries_separated rank_iff_supported]
  change (∑ i, FusionTable.Realization.pseudoUnitaryCount (table_laws i)) = _
  simp_rw [perronCount_eq]
  decide +kernel

end RankThree
end CatLib
