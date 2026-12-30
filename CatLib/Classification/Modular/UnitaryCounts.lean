/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:16:03 +08:00
-/
module

public import CatLib.Classification.LowRankBraidedUnitary
public import CatLib.Classification.Modular.UnitaryRanks
public import CatLib.Classification.Modular.PositiveCounts

/-! # Actual unitary modular categories and positive modular data

The forgetful comparison maps unitary ribbon equivalence classes
bijectively to positive data classes in these ranks. Degenerate
braidings are excluded by the S-matrix condition.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankRules
open CategoryTheory UnitaryFusionModel ModularRankModel FusionCenter GradedHilbert
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
universe u v w
variable {n : ℕ}

/-- Every positive model through rank five has a Hilbert space presentation. -/
theorem positive_unitary (hi : n ≤ 5) (X : Positive n) :
    Nonempty (UnitaryModel X.val.carrier) :=
  (unitaryModel_iff ((Nat.card_congr X.val.numbering.symm).trans_le
    ((Nat.card_fin _).trans_le hi))).mpr
    (pseudoUnitary_iff_positiveRibbon.mpr ⟨X.val.twist,X.property⟩)

def unitaryModularData (hi : n ≤ 5) : ModularClasses.{u,v} n ≃ Positive.Data.{w} n :=
  (modularClasses n (positive_unitary hi)).trans (Positive.classesEquivData hi)

theorem unitary_modular_count (hi : n ≤ 5) :
    Nat.card (ModularClasses.{u,v} n) = Positive.counts n :=
  (Nat.card_congr (unitaryModularData.{u,v,1} hi)).trans (Positive.card_data hi)

section
variable {ι : Type*} (W : FusionModel.{u,v,0} ℂ → Prop) (r : ι → ℕ)
    (inj : Function.Injective r)
    (cover : ∀ P, W P ↔ ∃ i, Nat.card (SimpleClass P.carrier) = r i)
    (hi : ∀ i, r i ≤ 5)

def unitaryModularDataByRank :
    Quotient (modularRelation W) ≃ Σ i, Positive.Data.{w} (r i) :=
  (modularByRank W r inj cover).trans (Equiv.sigmaCongrRight fun i => unitaryModularData (hi i))

include inj cover hi in
theorem unitary_modular_sum [Fintype ι] :
    modularCount W = ∑ i, Positive.counts (r i) := by
  let := fun i => Positive.finite_data.{1} (r i)
  rw [modularCount,Nat.card_congr (unitaryModularDataByRank.{u,v,1} W r inj cover hi),
    Nat.card_sigma]
  exact Finset.sum_congr rfl fun i _ => Positive.card_data (hi i)

end

theorem unitary_modular_counts : modularCount.{u,v} family = 44 := by
  let r (i : Fin 4) := i.val + 2
  have inj : Function.Injective r := fun _ _ e => Fin.ext (Nat.add_right_cancel e)
  have cover (P : FusionModel.{u,v,0} ℂ) :
      family P ↔ ∃ i, Nat.card (SimpleClass P.carrier) = r i := by
    unfold family r
    constructor
    · rintro ⟨l,h⟩
      exact ⟨⟨Nat.card (SimpleClass P.carrier) - 2,by omega⟩,by dsimp; omega⟩
    · rintro ⟨i,h⟩
      omega
  rw [unitary_modular_sum family r inj cover (by unfold r; intro i; omega)]
  decide +kernel

theorem unitary_modular_counts_through_five :
    modularCount.{u,v} (fun P => Nat.card (SimpleClass P.carrier) ≤ 5) = 45 := by
  let r (i : Fin 5) := i.val + 1
  have inj : Function.Injective r := fun _ _ e => Fin.ext (Nat.add_right_cancel e)
  have cover (P : FusionModel.{u,v,0} ℂ) :
      Nat.card (SimpleClass P.carrier) ≤ 5 ↔ ∃ i, Nat.card (SimpleClass P.carrier) = r i := by
    unfold r
    constructor
    · intro h
      let := SimpleClass.fintype ℂ P.carrier
      have l : 0 < Nat.card (SimpleClass P.carrier) :=
        Nat.card_pos_iff.mpr ⟨⟨fusionUnitClass ℂ⟩,inferInstance⟩
      exact ⟨⟨Nat.card (SimpleClass P.carrier) - 1,by omega⟩,by dsimp; omega⟩
    · rintro ⟨i,h⟩
      omega
  rw [unitary_modular_sum _ r inj cover (by unfold r; intro i; omega)]
  decide +kernel

end CatLib.LowRankRules
