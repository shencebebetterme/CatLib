/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:13:00 +08:00
-/
module

public import CatLib.Classification.Modular.UnitaryFamilies
public import CatLib.Classification.RuleClasses

/-! # Unitary modular equivalence classes grouped by rank -/

@[expose] public section
noncomputable section
namespace CatLib.UnitaryFusionModel
open CategoryTheory TensorCategory GradedHilbert ModularRankModel
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
universe u v w

def Modular.withMembership {W V : FusionModel.{u,v,0} ℂ → Prop}
    (P : Modular W) (h : V P.toUnitaryFusionModel.toFusionModel) : Modular V :=
  ⟨⟨.mk P.toUnitaryFusionModel (braiding := P.braiding) h,P.ribbon,P.good⟩,P.modular⟩

variable {ι : Type*} (W : FusionModel.{u,v,0} ℂ → Prop) (r : ι → ℕ)
    (inj : Function.Injective r)
    (cover : ∀ P, W P ↔ ∃ i, Nat.card (SimpleClass P.carrier) = r i)

/-- The equivalences need not come with any numbering of simple objects. -/
def modularByRank : Quotient (modularRelation W) ≃ Σ i, ModularClasses.{u,v} (r i) := by
  let f (i) (X : ModularOfRank.{u,v} (r i)) : Modular W :=
    X.withMembership ((cover _).mpr ⟨i,X.rank⟩)
  refine quotientEquivSigma _ _ f (fun _ _ _ => Iff.rfl) ?_ ?_
  · rintro i j P Q ⟨E,_⟩
    exact inj ((ModularOfRank.rank P).symm.trans
      ((Nat.card_congr (SimpleClass.equivOfEquivalence E.equiv)).trans (ModularOfRank.rank Q)))
  · intro P
    obtain ⟨i,hi⟩ := (cover _).mp P.member
    exact ⟨i,P.withMembership hi,(modularRelation W).refl P⟩

variable (models : ∀ i (X : Positive.{w} (r i)), Nonempty (UnitaryModel X.val.carrier))

def positiveByRank : Quotient (modularRelation W) ≃ Σ i, Positive.Classes.{w} (r i) :=
  (modularByRank W r inj cover).trans
    (Equiv.sigmaCongrRight fun i => modularClasses _ (models i))

include inj cover models in
theorem modularCount_sum [Fintype ι] :
    modularCount W = ∑ i, Nat.card (Positive.Classes.{w} (r i)) := by
  let := fun i => Positive.finite_classes.{w} (r i)
  exact (Nat.card_congr (positiveByRank W r inj cover models)).trans Nat.card_sigma

end CatLib.UnitaryFusionModel
