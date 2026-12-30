/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:48:40 +08:00
-/
module

public import CatLib.Modular.FixedMultiplicity
public import CatLib.Modular.DatumReindex

/-! # A single finite polynomial test for an abstract modular datum

The integral row ring fixes the slot counts, the unit and the duality.
The modular relations give the numerical balancing identity. What remains
is one system on the entries of the associator and braiding matrices
and their inverses.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum
open CategoryTheory FusionMultiplicity
universe z
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I k : Type z} [Field k] [Fintype I] [DecidableEq I] (D : ModularDatum k I)

/-- The finite slot rules of the integral row basis. -/
abbrev slotRules : Rules I (Fin D.based.slotBound) :=
  D.based.recouplingRules ⟨D.vacuum,D.vacuum_basis⟩

@[simp] theorem slotRules_unit : D.slotRules.unit = D.vacuum := by
  let h : D.based.IsUnital := ⟨D.vacuum,D.vacuum_basis⟩
  exact D.based.basis.injective (h.choose_spec.trans D.vacuum_basis.symm)

/-- The abstract balancing identity in the slot labelling. -/
theorem slotRules_balances : D.slotRules.Balances D.S (fun i => (D.T i)⁻¹) := by
  intro i j
  rw [D.slotRules_unit, D.balancing]
  refine Finset.sum_congr rfl fun l _ => ?_
  have he : D.based.coeff i j l = (Fintype.card (D.slotRules.Slot i j l) : ℤ) := by
    rw [D.based.card_slots ⟨D.vacuum,D.vacuum_basis⟩ i j l]
    exact (Int.toNat_of_nonneg (D.based.mul_nonneg i j l)).symm
  rw [he, Int.cast_natCast, mul_assoc]

/-- The ideal depends only on the given datum. -/
def realizationIdeal :=
  D.slotRules.modularIdeal D.based.dual D.based.dual_involutive
    (D.based.unique_vacuum ⟨D.vacuum,D.vacuum_basis⟩) (fun i => (D.T i)⁻¹) (D.S D.vacuum)

theorem realizationIdeal_fg : D.realizationIdeal.FG :=
  D.slotRules.modularIdeal_fg _ _ _ _ _

variable [IsAlgClosed k]

/-- Retain the integer multiplicities fixed by the row basis. -/
theorem realizable_iff_slotRules :
    D.IsRealizable ↔ D.slotRules.RealizesMatrices D.S (fun i => (D.T i)⁻¹) := by
  constructor
  · rintro ⟨C,c,b,⟨Q⟩⟩
    refine ⟨C,c,b,Q.indices,Q.ribbon,Q.toCategorification.multiplicity_card,?_,
      Q.sMatrix_eq,Q.twistScalar_eq⟩
    rw [D.slotRules_unit, ModularDimension.vacuum_label Q]
  · rintro ⟨C,c,b,e,r,_,hu,hs,ht⟩
    rw [D.slotRules_unit] at hu
    exact ⟨C,c,b,⟨D.categorificationOfMatrices r e hu hs ht⟩⟩

/-- Existence is equivalent to numerical recoupling and crossing matrices
satisfying the prescribed monodromy and vacuum equations. -/
theorem realizable_iff_symbols :
    D.IsRealizable ↔ D.slotRules.HasRibbonSymbols D.based.dual
      (fun i => (D.T i)⁻¹) (D.S D.vacuum) := by
  rw [D.realizable_iff_slotRules, D.slotRules.realizesMatrices_iff_symbols _ _
    D.based.dual D.based.dual_involutive (D.based.unique_vacuum ⟨D.vacuum,D.vacuum_basis⟩),
    D.slotRules_unit]
  exact ⟨fun h => h.2.2, fun h => ⟨fun i => congrArg Inv.inv (D.T_dual i),D.slotRules_balances,h⟩⟩

/-- No category, tensor product or choice of equivalence is quantified
on the right. The ground field is algebraically closed. -/
theorem realizable_iff_proper : D.IsRealizable ↔ D.realizationIdeal ≠ ⊤ :=
  D.realizable_iff_symbols.trans (D.slotRules.modularIdeal_ne_top_iff _ _ _ _ _).symm

/-- Any finite label type can be numbered in the field universe before
forming the polynomial ideal. -/
theorem realizable_iff_proper_reindex {J : Type*} [Fintype J] [DecidableEq J]
    (E : ModularDatum k J) (e : I ≃ J) :
    E.IsRealizable ↔ (E.reindex e).realizationIdeal ≠ ⊤ :=
  (E.reindex_realizable_iff e).symm.trans (E.reindex e).realizable_iff_proper

end CatLib.ModularDatum
