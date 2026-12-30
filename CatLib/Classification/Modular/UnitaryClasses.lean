/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:58:54 +08:00
-/
module

public import CatLib.Classification.Modular.NondegenerateOrbit
public import CatLib.FusionCategory.Grothendieck.UnitaryBraidedClasses
public import CatLib.FusionCategory.Grothendieck.UnitaryRibbonClasses
public import CatLib.FusionCategory.NondegenerateEquivalence

/-! # Unitary ribbon and modular classes at the Perron dimension -/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open CategoryTheory TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
universe u v
variable {n : ℕ} {t : FusionTable n} {a d} (h : t.Laws a d)

namespace UnitaryRibbonRealization

def perronEquiv (p : ∀ P : BraidedRealization.{u,v} ℂ h,
    IsPseudoUnitary P.C → Nonempty (GradedHilbert.UnitaryModel P.C)) :
    Quotient (ribbonSetoid.{u,v} h) ≃ BraidedRealization.DimensionFiber h (t.globalFPDim : ℂ) :=
  (braidedClasses h).trans (UnitaryBraidedRealization.perronEquiv h p)

theorem unitaryRibbonCount_eq_braided :
    unitaryRibbonCount h = UnitaryBraidedRealization.unitaryBraidedCount h :=
  Nat.card_congr (braidedClasses h)

theorem unitaryRibbonCount_eq (p : ∀ P : BraidedRealization.{1,0} ℂ h,
    IsPseudoUnitary P.C → Nonempty (GradedHilbert.UnitaryModel P.C)) :
    unitaryRibbonCount h = BraidedRealization.pseudoUnitaryCount h :=
  Nat.card_congr (perronEquiv h p)

end UnitaryRibbonRealization

namespace UnitaryModularRealization

variable {h} in
def underlying (P : UnitaryModularRealization h) : BraidedRealization.Nondegenerate h :=
  ⟨P.toBraidedRealization,P.ribbon.isMugerNondegenerate_of_isModular ℂ P.modular⟩

/-- The subfamily with nonsingular S-matrix is classified by the
nondegenerate part of the same Perron fiber. -/
def perronEquiv (p : ∀ P : BraidedRealization.{u,v} ℂ h,
    IsPseudoUnitary P.C → Nonempty (GradedHilbert.UnitaryModel P.C)) :
    Quotient (ribbonSetoid.{u,v} h) ≃ BraidedRealization.NondegenerateFiber h
      (t.globalFPDim : ℂ) := by
  let s := BraidedRealization.nondegenerateSetoid.{u,v} h
  let f : UnitaryModularRealization.{u,v} h → _ := underlying
  let e : Quotient (ribbonSetoid h) ≃ Quotient (s.comap f) :=
    Quotient.congr (Equiv.refl _) (fun P Q => UnitaryRibbonRealization.ribbonSetoid_iff_braided
      P.toUnitaryRibbonRealization Q.toUnitaryRibbonRealization)
  refine e.trans (quotientFiberEquiv s _ _ f
    (fun P => P.toRealization.pseudoUnitary_iff.mp (Unitary.pseudoUnitary P.C)) ?_)
  intro P eq
  obtain ⟨Q,E,_⟩ := BraidedRealization.marked_unitary.{u,v} P.val
    (p P.val (P.val.toRealization.pseudoUnitary_iff.mpr eq)).some
  have nd := (IsMugerNondegenerate.iff_of_equivalence E.equiv.functor).mpr P.property
  exact ⟨Q.canonical.withModular
    (Q.canonical.ribbon.isModular_of_isMugerNondegenerate ℂ nd),⟨E⟩⟩

theorem unitaryModularCount_eq (p : ∀ P : BraidedRealization.{1,0} ℂ h,
    IsPseudoUnitary P.C → Nonempty (GradedHilbert.UnitaryModel P.C)) :
    unitaryModularCount h = BraidedRealization.nondegeneratePseudoCount h :=
  Nat.card_congr (perronEquiv h p)

end UnitaryModularRealization
end CatLib.FusionTable
