/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:01:46 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.BraidedRank
public import CatLib.FusionCategory.Finiteness.ModularRank
public import CatLib.FusionCategory.Grothendieck.RealizationClasses
public import CatLib.Modular.NondegenerateSMatrix

/-!
# Nondegenerate braided and modular classes by fusion rule and rank

The equivalences on the two subfamilies are the same linear equivalences
as for arbitrary realizations. Forgetting the numbering is built into
these relations. Rank classes use the existing unnumbered braided and
numbered modular models.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
-- Object and morphism universes are independent in the underlying models.
-- Their maxima agree in the sorts of the subtypes and quotient types.
set_option linter.checkUnivs false
universe u v

namespace FusionTable

variable {n : ℕ} {t : FusionTable n} {unit dual} (h : t.Laws unit dual)

namespace BraidedRealization

/-- All nondegenerate braided realizations of the given fusion table. -/
abbrev Nondegenerate := {P : BraidedRealization.{u,v,0} ℂ h // IsMugerNondegenerate P.C}

def nondegenerateSetoid : Setoid (Nondegenerate.{u,v} h) :=
  Setoid.comap Subtype.val (braidedSetoid ℂ h)

/-- When nondegeneracy follows from the fusion table, the unrestricted
classification already counts the nondegenerate classes. -/
def nondegenerateClassesEquiv
    (w : ∀ P : BraidedRealization.{u,v,0} ℂ h, IsMugerNondegenerate P.C) :
    Quotient (nondegenerateSetoid.{u,v} h) ≃ Quotient (braidedSetoid ℂ h) :=
  Quotient.congr (Equiv.subtypeUnivEquiv w) (fun _ _ => Iff.rfl)

theorem finite_nondegenerate : Finite (Quotient (nondegenerateSetoid.{u,v} h)) := by
  apply finite_braided_quotient_of_rank_le (n := n) (fun P : Nondegenerate h => P.val.C)
  intro P
  exact le_of_eq ((Nat.card_congr P.val.labels.symm).trans (Nat.card_fin _))

end BraidedRealization

namespace RibbonRealization

/-- All modular ribbon realizations of the given fusion table. -/
abbrev Modular := {P : RibbonRealization.{u,v,0} ℂ h // P.ribbon.IsModular ℂ}

def modularSetoid : Setoid (Modular.{u,v} h) :=
  Setoid.comap Subtype.val (ribbonSetoid ℂ h)

/-- The braided equivalence classes represented by modular categories.
The equivalences themselves need not preserve twists. -/
def underlyingBraidedSetoid : Setoid (Modular.{u,v} h) :=
  Setoid.comap (fun P => P.val.toBraidedRealization) (BraidedRealization.braidedSetoid ℂ h)

theorem finite_underlyingBraided : Finite (Quotient (underlyingBraidedSetoid.{u,v} h)) := by
  apply finite_braided_quotient_of_rank_le (n := n) (fun P : Modular h => P.val.C)
  intro P
  exact le_of_eq ((Nat.card_congr P.val.labels.symm).trans (Nat.card_fin _))

/-- Restricting to modular objects does not change the classes if all
ribbon realizations are modular. -/
def modularClassesEquiv (w : ∀ P : RibbonRealization.{u,v,0} ℂ h, P.ribbon.IsModular ℂ) :
    Quotient (modularSetoid.{u,v} h) ≃ Quotient (ribbonSetoid ℂ h) :=
  Quotient.congr (Equiv.subtypeUnivEquiv w) (fun _ _ => Iff.rfl)

theorem finite_modular : Finite (Quotient (modularSetoid.{u,v} h)) := by
  apply finite_ribbon_quotient_of_rank_le (n := n) (fun P : Modular h => P.val.ribbon)
  intro P
  exact le_of_eq ((Nat.card_congr P.val.labels.symm).trans (Nat.card_fin _))

/-- Forget the twist but retain nondegeneracy and the actual fusion rule. -/
def forgetModularRibbon : Quotient (modularSetoid.{u,v} h) →
    Quotient (BraidedRealization.nondegenerateSetoid.{u,v} h) :=
  Quotient.map (fun P => ⟨P.val.toBraidedRealization,by
    let := BraidedFusionCategory.ofExisting ℂ P.val.C
    exact P.val.ribbon.isMugerNondegenerate_of_isModular ℂ P.property⟩)
    (fun _ _ ⟨E,_⟩ => ⟨E⟩)

end RibbonRealization
end FusionTable

namespace BraidedRankModel

/-- Nondegeneracy at fixed rank, without a choice of twist. -/
abbrev Nondegenerate (n : ℕ) :=
  {P : BraidedRankModel.{u,v} n // IsMugerNondegenerate P.carrier}

namespace Nondegenerate

def braidedSetoid (n : ℕ) : Setoid (Nondegenerate.{u,v} n) :=
  Setoid.comap Subtype.val (BraidedRankModel.braidedSetoid n)

abbrev Classes (n : ℕ) := Quotient (braidedSetoid.{u,v} n)

theorem finite_classes (n : ℕ) : Finite (Classes.{u,v} n) :=
  finite_braided_quotient_of_rank_le (n := n) (fun P : Nondegenerate n => P.val.carrier)
    (fun P => P.val.rank.le)

end Nondegenerate
end BraidedRankModel

namespace ModularRankModel

/-- Actual linear ribbon equivalence classes at fixed rank. -/
abbrev Classes (n : ℕ) := Quotient (ribbonSetoid.{u} n)

/-- A braided equivalence of modular categories need not preserve the
chosen twist. -/
def underlyingBraidedSetoid (n : ℕ) : Setoid (ModularRankModel.{u} n) :=
  LinearBraidedEquivalence.familySetoid ℂ (fun P => P.carrier)

abbrev BraidedClasses (n : ℕ) := Quotient (underlyingBraidedSetoid.{u} n)

/-- The underlying nondegenerate braiding, retaining the rank. -/
def toNondegenerate {n : ℕ} (P : ModularRankModel.{u} n) :
    BraidedRankModel.Nondegenerate.{u,0} n :=
  ⟨{ carrier := P.carrier
     rank := (Nat.card_congr P.numbering.symm).trans (Nat.card_fin _) },
    P.twist.isMugerNondegenerate_of_isModular ℂ P.modular.modular⟩

def forgetRibbon {n : ℕ} : Classes.{u} n → BraidedRankModel.Nondegenerate.Classes.{u,0} n :=
  Quotient.map toNondegenerate (fun _ _ ⟨E,_⟩ => ⟨E⟩)

end ModularRankModel
end CatLib
