/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:44:31 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.UnitaryBraidedRealization
public import CatLib.FusionCategory.Unitarity.PseudoUnitary

/-! # Marked unitary ribbon and modular realizations

On a unitary braided fusion category the compatible unitary ribbon is
unique. Consequently it adds no choices even before taking equivalence
classes. This applies equally well to degenerate braidings.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
universe u v

/-- A marked unitary braided category with a compatible ribbon. -/
structure UnitaryRibbonRealization {n : ℕ} {t : FusionTable n} {a d} (h : t.Laws a d)
    extends UnitaryBraidedRealization.{u,v} h where
  ribbon : RibbonStructure C
  good : IsUnitaryRibbon ribbon

/-- Require the actual S-matrix of the compatible ribbon to be nonsingular. -/
structure UnitaryModularRealization {n : ℕ} {t : FusionTable n} {a d} (h : t.Laws a d)
    extends UnitaryRibbonRealization.{u,v} h where
  modular : ribbon.IsModular ℂ

variable {n : ℕ} {t : FusionTable n} {a d} {h : t.Laws a d}

namespace UnitaryRibbonRealization

variable (P : UnitaryRibbonRealization h)

@[instance_reducible] instance : UnitaryRibbonFusionCategory P.C where
  toPremodularCategory := PremodularCategory.ofRibbon ℂ P.ribbon
  cstar := P.cstar
  unitaryMonoidal := P.unitaryMonoidal
  unitaryRibbon := P.good

def toRibbonRealization : RibbonRealization ℂ h :=
  .mk P.toUnitaryBraidedRealization.toBraidedRealization P.ribbon

theorem positive : PositiveRibbon P.ribbon := P.good.positive

def withModular (m : P.ribbon.IsModular ℂ) : UnitaryModularRealization h := ⟨P,m⟩

end UnitaryRibbonRealization

namespace UnitaryModularRealization

variable (P : UnitaryModularRealization h)

@[instance_reducible] instance : UMTC P.C where
  toUnitaryRibbonFusionCategory := inferInstanceAs (UnitaryRibbonFusionCategory
    P.toUnitaryRibbonRealization.C)
  modular := P.modular

def toRibbonRealization : RibbonRealization ℂ h :=
  P.toUnitaryRibbonRealization.toRibbonRealization

end UnitaryModularRealization

namespace UnitaryBraidedRealization

/-- The canonical ribbon, on the original Hilbert structure. -/
def canonical (P : UnitaryBraidedRealization h) : UnitaryRibbonRealization h :=
  ⟨P,(Unitary.existsUnique_unitaryRibbon (C := P.C)).exists.choose,
    (Unitary.existsUnique_unitaryRibbon (C := P.C)).exists.choose_spec⟩

@[simp] theorem canonical_forget (P : UnitaryRibbonRealization h) :
    P.toUnitaryBraidedRealization.canonical = P := by
  obtain ⟨P,r,u⟩ := P
  have e := P.canonical.good.unique u
  cases e
  rfl

@[simp] theorem forget_canonical (P : UnitaryBraidedRealization h) :
    P.canonical.toUnitaryBraidedRealization = P := rfl

variable (h)

/-- The two types of realizations are equivalent with no change of labels. -/
def canonicalEquiv : UnitaryBraidedRealization.{u,v} h ≃ UnitaryRibbonRealization.{u,v} h where
  toFun := canonical
  invFun := UnitaryRibbonRealization.toUnitaryBraidedRealization
  left_inv := forget_canonical
  right_inv := canonical_forget

theorem canonical_injective : Function.Injective (canonical.{u,v} (h := h)) :=
  (canonicalEquiv h).injective

theorem canonical_surjective : Function.Surjective (canonical.{u,v} (h := h)) :=
  (canonicalEquiv h).surjective

end UnitaryBraidedRealization
end CatLib.FusionTable
