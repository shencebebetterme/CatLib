/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:08:23 +08:00
-/
module

public import CatLib.Classification.RankFive.Sphericality
public import CatLib.Classification.RankFive.GoldenOrbit
public import CatLib.Classification.RankFive.Integral.DegreeVectors
public import CatLib.Classification.PseudoUnitaryCounts
public import CatLib.Models.RankFive.Dimension
public import CatLib.Models.NearGroupFour.Dimension

/-!
# Pseudo-unitary tensor classes in rank five

All realizations of a fixed table have pseudo-unitary conjugates.
An integral Perron dimension gives one fiber, and the four quadratic
rows treated here have two equinumerous fibers. No simplicity of a
fiber is assumed.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory FusionTable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u v
variable {m : Model}

/-- Spherical descent does not change the specified fusion rules. -/
theorem pseudoUnitary_conjugate (P : Realization ℂ (table_laws m)) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, IsPseudoUnitary (P.conjugate σ.toRingEquiv).C :=
  (spherical_and_pseudoUnitary ((Nat.card_congr P.labels.symm).trans (Nat.card_fin _))).2

/-- The common integral character covers the nine integral rows,
including both compatible based rings of global dimension 24. -/
theorem tensor_count_integral (mem : m ∈ integralTensorModels) :
    Nat.card (Quotient (Realization.tensorSetoid.{u,v} ℂ (table_laws m))) =
      Nat.card (Realization.DimensionFiber.{u,v} (table_laws m) ((table m).globalFPDim : ℂ)) := by
  obtain ⟨r,ch⟩ := integralTensor_character mem
  exact Realization.tensor_count_nat (ch.global_eq_nat r.order_eq_sum.symm)

theorem tensor_count_near (s : NearGroupFour.Shape) :
    Nat.card (Quotient (Realization.tensorSetoid.{u,v} ℂ (table_laws (NearGroupFour.row s)))) =
      2 * Nat.card (Realization.DimensionFiber.{u,v} (table_laws (NearGroupFour.row s))
        ((table (NearGroupFour.row s)).globalFPDim : ℂ)) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact Realization.tensor_count_quadratic (h := table_laws (NearGroupFour.row s))
    (pseudoUnitary_conjugate (m := (NearGroupFour.row s))) 16 8 2
    (by norm_num; exact NearGroupFour.global_dimension s) 3 (by decide +kernel)

theorem tensor_count_izumi :
    Nat.card (Quotient (Realization.tensorSetoid.{u,v} ℂ (table_laws .izumiEquivariantization))) =
      2 * Nat.card (Realization.DimensionFiber.{u,v} (table_laws .izumiEquivariantization)
        ((table .izumiEquivariantization).globalFPDim : ℂ)) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact Realization.tensor_count_quadratic (h := table_laws .izumiEquivariantization)
    (pseudoUnitary_conjugate (m := .izumiEquivariantization)) 48 24 3
    (by norm_num; exact extremal_character.globalFPDim_eq.trans extremal_global_dimension)
    5 (by decide +kernel)

theorem tensor_count_adjointEight :
    Nat.card (Quotient (Realization.tensorSetoid.{u,v} ℂ (table_laws .adjointSU2Level8))) =
      2 * Nat.card (Realization.DimensionFiber.{u,v} (table_laws .adjointSU2Level8)
        ((table .adjointSU2Level8).globalFPDim : ℂ)) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact Realization.tensor_count_quadratic (h := table_laws .adjointSU2Level8)
    (pseudoUnitary_conjugate (m := .adjointSU2Level8)) 15 5 5
    (by norm_num; exact GoldenOrbit.global_dimension) 3 (by decide +kernel)

end CatLib.RankFive
