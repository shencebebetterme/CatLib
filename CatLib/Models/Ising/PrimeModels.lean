/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:11:38 +08:00
-/
module

public import CatLib.Models.Ising.Classification
public import CatLib.Classification.Modular.PrimeModel
public import CatLib.Classification.Modular.RankClasses
public import CatLib.FusionCategory.MugerRank

/-! # The Ising row of the prime modular catalogue

Every braided realization is nondegenerate and admits a ribbon. Every
ribbon is modular and prime. Consequently the unrestricted classification
computes the two quotients used for the rank decomposition.
-/

@[expose] public section
noncomputable section
namespace CatLib.Ising
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
local notation "I" => RankThree.table_laws RankThree.Model.ising

/-- All twists on a braided Ising category are prime modular. -/
theorem Marking.prime {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (Q : Marking C) (r : RibbonStructure C) : r.IsPrimeModular ℂ := by
  apply RibbonStructure.isPrimeModular_of_prime_rank (Q.modular r)
  rw [Nat.card_congr Q.indices.symm, Nat.card_fin]
  decide

/-- The additional primality requirement in the catalogue is automatic. -/
def primeModels : PrimeModularRule.Model .ising ≃ RibbonRealization.{1,0} ℂ I where
  toFun P := P.toRibbonRealization
  invFun P := by
    let := BraidedFusionCategory.ofExisting ℂ P.C
    exact ⟨P,Marking.prime P.identification P.ribbon⟩
  left_inv _ := rfl
  right_inv _ := rfl

universe u v

theorem braided_nondegenerate (P : BraidedRealization.{u,v} ℂ I) : IsMugerNondegenerate P.C := by
  let := BraidedFusionCategory.ofExisting ℂ P.C
  exact Marking.nondegenerate P.identification

theorem ribbon_modular (P : RibbonRealization.{u,v} ℂ I) : P.ribbon.IsModular ℂ := by
  let := BraidedFusionCategory.ofExisting ℂ P.C
  exact Marking.modular P.identification P.ribbon

theorem nondegenerate_ribbon (P : BraidedRealization.Nondegenerate.{u,v} I) :
    Nonempty (RibbonStructure P.val.C) := by
  let := BraidedFusionCategory.ofExisting ℂ P.val.C
  exact ⟨Marking.ribbons P.val.identification false⟩

/-- The eight nondegenerate braided classes in the Ising row. -/
theorem card_nondegenerate :
    Nat.card (Quotient (BraidedRealization.nondegenerateSetoid.{1,0} I)) = 8 :=
  (Nat.card_congr (BraidedRealization.nondegenerateClassesEquiv I
    braided_nondegenerate)).trans card_classes.2.1

/-- The sixteen modular ribbon classes in the Ising row. -/
theorem card_modular :
    Nat.card (Quotient (RibbonRealization.modularSetoid.{1,0} I)) = 16 :=
  (Nat.card_congr (RibbonRealization.modularClassesEquiv I
    ribbon_modular)).trans card_classes.2.2

end CatLib.Ising
