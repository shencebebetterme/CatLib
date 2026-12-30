/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:48:32 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.UnitaryRibbonRealization

/-! # Unitary ribbon equivalence classes

The compatible ribbon is intrinsic to a braided unitary category. Its
twist is preserved objectwise by every braided unitary equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open CategoryTheory TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
universe u v
variable {n : ℕ} {t : FusionTable n} {a d} {h : t.Laws a d}

namespace UnitaryRibbonRealization

variable (h) in
def ribbonSetoid : Setoid (UnitaryRibbonRealization.{u,v} h) :=
  (RibbonRealization.ribbonSetoid ℂ h).comap toRibbonRealization

theorem ribbonSetoid_iff_braided (P Q : UnitaryRibbonRealization.{u,v} h) :
    (ribbonSetoid h).r P Q ↔ (UnitaryBraidedRealization.braidedSetoid h).r
      P.toUnitaryBraidedRealization Q.toUnitaryBraidedRealization :=
  RibbonStructure.equivalentOver_iff_braided_of_positive P.positive Q.positive

theorem ribbonSetoid_iff (P Q : UnitaryRibbonRealization.{u,v} h) :
    (ribbonSetoid h).r P Q ↔
      ∃ (F : P.C ⥤ Q.C) (_ : F.Braided),
        IsUnitaryMonoidalEquivalence F ∧ PreservesTwist F P.ribbon.θ Q.ribbon.θ :=
  RibbonStructure.equivalentOver_iff_unitary P.positive Q.positive

variable (h)

/-- Forgetting the compatible ribbon retains exactly the same equivalence classes. -/
def braidedClasses :
    Quotient (ribbonSetoid.{u,v} h) ≃ Quotient (UnitaryBraidedRealization.braidedSetoid h) :=
  Quotient.congr (UnitaryBraidedRealization.canonicalEquiv h).symm ribbonSetoid_iff_braided

def unitaryRibbonCount := Nat.card (Quotient (ribbonSetoid.{1,0} h))

end UnitaryRibbonRealization

namespace UnitaryModularRealization

variable (h) in
def ribbonSetoid : Setoid (UnitaryModularRealization.{u,v} h) :=
  (UnitaryRibbonRealization.ribbonSetoid h).comap toUnitaryRibbonRealization

theorem ribbonSetoid_iff (P Q : UnitaryModularRealization.{u,v} h) :
    (ribbonSetoid h).r P Q ↔
      ∃ (F : P.C ⥤ Q.C) (_ : F.Braided),
        IsUnitaryMonoidalEquivalence F ∧ PreservesTwist F P.ribbon.θ Q.ribbon.θ :=
  UnitaryRibbonRealization.ribbonSetoid_iff _ _

variable (h) in
def unitaryModularCount := Nat.card (Quotient (ribbonSetoid.{1,0} h))

end UnitaryModularRealization
end CatLib.FusionTable
