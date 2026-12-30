/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:00:55 +08:00
-/
module

public import CatLib.Classification.RankFour.ModelDimension
public import CatLib.Classification.RankFour.Sphericality
public import CatLib.Models.RankFour.DimensionOrbits
public import CatLib.FusionCategory.Grothendieck.PseudoUnitaryClasses

/-!
# Reduction of rank-four tensor classes to the Perron fiber

The Fibonacci square has a second orbit of intrinsic dimensions.
On every other table the pseudo-unitary fiber and the roots of the
principal factor parametrize all tensor classes. The degree of the
factor is a multiplicity in the class count.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory FusionTable Polynomial ModelDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
universe u v

theorem ModelDimension.principal_perron (m : Model) :
    aeval (m.table.globalFPDim : ℂ) (principal m) = 0 := by
  apply principal_of_separated m _ (complementMax_lt m)
  have fp := m.table_laws.fpDim_dimensionCharacter
  rw [← model_charpoly,fp.globalFPDim_eq,Complex.ofReal_sum]
  simp_rw [Complex.ofReal_pow]
  apply m.table_laws.character_root
  · intro e
    exact (Complex.ofReal_ne_zero.mpr (fp.positive 0).ne') (congrFun e 0)
  · intro i
    exact congrArg ((↑) : ℝ → ℂ) (m.table_laws.fpDim_dual i)
  · intro i j
    exact_mod_cast fp.map_mul i j

variable {m : Model} (ne : m ≠ .fibonacciSquared)

include ne in
theorem Model.pseudoUnitary_conjugate (R : Realization ℂ m.table_laws) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, IsPseudoUnitary (R.conjugate σ.toRingEquiv).C := by
  let := Fintype.ofEquiv _ R.labels
  have rank := (Nat.card_congr R.labels.symm).trans (Nat.card_fin _)
  have only := Model.unique_of_represents R.labels
    (show m.Represents R.C from ⟨R.identification⟩)
  exact (galois_dichotomy_of_rank_four rank (FusionCenter.simpleDoubleDualIso ℂ)).resolve_right
    (fun bad => ne (only.unique ⟨R.identification⟩ bad.2.1))

/-- Comparison of actual tensor classes with the pseudo-unitary fiber,
including a choice of global dimension. -/
def Model.perronEquiv :
    Quotient (Realization.tensorSetoid.{u,v} ℂ m.table_laws) ≃
      {z : ℂ // aeval z (principal m) = 0} ×
        Realization.DimensionFiber m.table_laws (m.table.globalFPDim : ℂ) :=
  Realization.perronEquiv (principal_monic m) (principal_irreducible m)
    (principal_perron m) (Model.pseudoUnitary_conjugate ne)

include ne in
theorem Model.tensor_count_perron :
    Nat.card (Quotient (Realization.tensorSetoid.{u,v} ℂ m.table_laws)) =
      principalDegree m *
        Nat.card (Realization.DimensionFiber.{u,v} m.table_laws (m.table.globalFPDim : ℂ)) := by
  rw [Nat.card_congr (Model.perronEquiv ne),Nat.card_prod,card_principal_roots,principal_degree]

end CatLib.RankFour
