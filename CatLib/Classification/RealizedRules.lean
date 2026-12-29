/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:15:23 +08:00
-/
module

public import CatLib.Classification.Categorifications

/-! # Realized fusion rules as a quotient

Classify categories up to an isomorphism of fusion rules. This gives
a coarser quotient than linear tensor equivalence. As soon as every
separated row is realized, its index set is equivalent to this quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace FusionModel

/-- Isomorphisms preserve the unit and all tensor multiplicities,
without a prescribed ordering of the simple objects. -/
def ruleRelation (W : FusionModel ℂ → Prop) : Setoid (Subtype W) where
  r P Q := Nonempty (FusionRulesEquiv ℂ P.val.carrier Q.val.carrier)
  iseqv := ⟨fun _ => ⟨⟨Equiv.refl _,rfl,fun _ _ _ => rfl⟩⟩,
    fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

end FusionModel

namespace FusionTable.Entry
variable {ι : Type*} (rows : ι → Entry) (sep : Separated rows)
    {W : FusionModel.{1,0,0} ℂ → Prop} (cover : ∀ P, W P ↔ Supported rows P)
    (rep : ∀ i, Realization.{1,0,0} ℂ (rows i).laws)

/-- Send each category to its fusion-rule row. The inverse uses a chosen
actual categorification of that row. -/
def ruleClasses : Quotient (FusionModel.ruleRelation W) ≃ ι := by
  let f := fun i => Quotient.mk (FusionModel.ruleRelation W)
    (forgetNumbering rows cover i (rep i))
  have a (i) : Relabels (categoryRule ℂ (rep i).C) (rows i).table := by
    let := SimpleClass.fintype ℂ (rep i).C
    exact (categorification_iff_relabels ℂ _).mp ⟨(rep i).identification⟩
  refine (Equiv.ofBijective f ⟨?_,?_⟩).symm
  · intro i j e
    have h : Nonempty (FusionRulesEquiv ℂ (rep i).C (rep j).C) := Quotient.exact e
    exact sep i j ((a i).symm.trans ((FusionRulesEquiv.nonempty_iff_relabels.mp h).trans (a j)))
  · intro x
    obtain ⟨P,rfl⟩ := Quotient.exists_rep x
    obtain ⟨i,h⟩ := (cover _).mp P.property
    refine ⟨i,Quotient.sound ?_⟩
    let := SimpleClass.fintype ℂ P.val.carrier
    exact FusionRulesEquiv.nonempty_iff_relabels.mpr
      ((a i).trans ((categorification_iff_relabels ℂ (rows i).laws).mp h).symm)

end FusionTable.Entry
end CatLib
