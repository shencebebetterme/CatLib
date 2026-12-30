/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:12:08 +08:00
-/
module

public import CatLib.LieTheory.SerreFaithful
public import CatLib.HopfAlgebra.Quantum.FrobeniusClassical
public import CatLib.HopfAlgebra.Quantum.SmallDimensionOne

/-! # Identification of the primitive Lie algebra with the classical one

The coefficient of a Verma vacuum of weight ℓρ factors through the
period quotient and takes value one on every period Cartan bracket.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false

variable {k ι : Type*} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι] (D : Datum k ι)
    {l : ℕ} (odd : Odd l) (hl : 1 < l) (hp : ∀ i, IsPrimitiveRoot (D.param i) l)
    (hc : D.toCartanDatum.IsFiniteType) (hedge : ∀ i j, i ≠ j → D.mult i j < l)

include hc hedge in
theorem serreComparison_bijective : Function.Bijective (serreComparison D odd hl hp) := by
  refine ⟨Serre.injective_of_genE_ne_zero D.toCartanDatum hc _ ?_,
    serreComparison_surjective D odd hl hp⟩
  obtain ⟨f,_,hf⟩ := exists_reducedOneVermaCoefficient D odd hl hp hedge
  intro i hi
  have ez : periodRoot D odd hl hp .pos i = 0 :=
    (serreComparison_gen D odd hl hp i).2.1.symm.trans hi
  have hz : reduce D 1 (dp D .pos i l) = 0 := congrArg Subtype.val ez
  have e := hf i
  rw [← reduce_lie_pos_neg D odd hl hp i (by omega) le_rfl, hz, zero_lie, map_zero] at e
  exact zero_ne_one e

end CatLib.QuantumGroup.Lusztig
