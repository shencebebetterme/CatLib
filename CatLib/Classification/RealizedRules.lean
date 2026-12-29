/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:15:23 +08:00
-/
module

public import CatLib.Classification.Categorifications
public import CatLib.Classification.FusionRuleQuotient
public import CatLib.FusionCategory.Grothendieck.RealizationResize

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

universe u v

namespace FusionModel

/-- Isomorphisms preserve the unit and all tensor multiplicities,
without a prescribed ordering of the simple objects. -/
def ruleRelation (W : FusionModel.{u,v,0} ℂ → Prop) : Setoid (Subtype W) :=
  FusionTable.ruleSetoid (fun P => categoryRule ℂ P.val.carrier)

/-- Fusion-rule classes of all complex fusion categories of a fixed rank.
The two category universes can be chosen independently. -/
abbrev RuleClasses (n : ℕ) :=
  Quotient (ruleRelation (fun P : FusionModel.{u,v,0} ℂ => Nat.card (SimpleClass P.carrier) = n))

theorem ruleRelation_iff {W : FusionModel ℂ → Prop} {P Q : Subtype W} :
    (ruleRelation W).r P Q ↔ Nonempty (FusionRulesEquiv ℂ P.val.carrier Q.val.carrier) :=
  FusionRulesEquiv.nonempty_iff_relabels.symm

end FusionModel

namespace FusionTable.Entry
variable {ι : Type*} (rows : ι → Entry) (sep : Separated rows)
    {W : FusionModel.{u,v,0} ℂ → Prop} (cover : ∀ P, W P ↔ Supported rows P)
    (rep : ∀ i, Realization.{u,v,0} ℂ (rows i).laws)

theorem supported_iff_relabels (P : FusionModel ℂ) :
    Supported rows P ↔ ∃ i, Relabels (categoryRule ℂ P.carrier) (rows i).table := by
  let := SimpleClass.fintype ℂ P.carrier
  exact exists_congr fun i => categorification_iff_relabels ℂ (rows i).laws

/-- Send each category to its fusion-rule row. The inverse uses a chosen
actual categorification of that row. -/
def ruleClasses : Quotient (FusionModel.ruleRelation W) ≃ ι := by
  refine ruleClassesEquiv (X := Subtype W) (fun P => categoryRule ℂ P.val.carrier)
    rows sep ?_ ?_
  · exact fun P => (supported_iff_relabels rows P.val).mp ((cover _).mp P.property)
  · intro i
    exact ⟨forgetNumbering rows cover i (rep i),(rep i).relabels⟩

/-- An ordinary list of representatives supplies models in any category
universes, with their original markings. -/
def ruleClassesOfModels (models : ∀ i, Realization.{1,0} ℂ (rows i).laws) :
    Quotient (FusionModel.ruleRelation W) ≃ ι :=
  ruleClasses rows sep cover (fun i => (models i).resize.{u,v})

end FusionTable.Entry
end CatLib
