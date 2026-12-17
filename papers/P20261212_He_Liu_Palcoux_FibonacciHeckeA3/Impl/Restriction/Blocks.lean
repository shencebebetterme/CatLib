/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import CatLib.FusionCategory.Center.TransferBlocks
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.DualRings
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction

/-! # Commutativity of each partner from the induced-unit multiplicities -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter
open CategoryTheory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (h : HeckeCenter C)

/-- The matrix-block isomorphism of Proposition 2.1 for the chosen labeling. -/
def blocks : ℂ ⊗[ℤ] GrothendieckRing C ≃ₐ[ℂ] Blocks h.m :=
  let := SimpleClass.fintype ℂ C
  InducedUnit.transferBlocks h.p h.e

theorem commutes_iff :
    (∀ a b : GrothendieckRing C, a * b = b * a) ↔ ∀ i, h.m i ≤ 1 :=
  grothendieck_commutes_iff h.blocks

theorem rank_two_iff_noncommutative_seven :
    heckeRank h.m = 2 ↔ Nat.card (SimpleClass C) = 7 ∧
      ∃ a b : GrothendieckRing C, a * b ≠ b * a :=
  h.fixed.rank_two_iff_noncommutative_seven h.blocks

theorem commutative_seven_of_ten (ten : heckeRank h.m = 10) :
    Nat.card (SimpleClass C) = 7 ∧ ∀ a b : GrothendieckRing C, a * b = b * a :=
  h.fixed.commutative_seven_of_ten h.blocks ten

/-- All nine fixed vectors have a repeated constituent except for the
one with Hecke module rank ten. -/
theorem commutes_iff_ten :
    (∀ a b : GrothendieckRing C, a * b = b * a) ↔ heckeRank h.m = 10 := by
  rw [h.commutes_iff]
  obtain ⟨j,eq⟩ := isFixed_iff.mp h.fixed
  rw [eq]
  exact (show ∀ k : Fin 9, (∀ i, fixedList k i ≤ 1) ↔ heckeRank (fixedList k) = 10 by
    decide +kernel) j

end CatLib.MoritaClassification.HeckeCenter
