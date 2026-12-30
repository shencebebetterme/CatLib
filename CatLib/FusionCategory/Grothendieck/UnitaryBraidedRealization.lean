/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:42:44 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.UnitaryClasses
public import CatLib.FusionCategory.Unitarity.BraidedEquivalence

/-! # Unitary braided realizations and dagger-preserving equivalences

Galindo's theorem makes every braiding on the given C*-tensor category
unitary. Reutter's theorem replaces every braided tensor equivalence
by one with a unitary tensorator and a dagger-preserving functor.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000
universe u v

namespace FusionTable

structure UnitaryBraidedRealization {n : ℕ} {t : FusionTable n} {a d} (h : t.Laws a d)
    extends UnitaryRealization.{u,v} h where
  [braiding : BraidedCategory C]

attribute [instance] UnitaryBraidedRealization.braiding

namespace UnitaryBraidedRealization

variable {n : ℕ} {t : FusionTable n} {a d} {h : t.Laws a d}

@[instance_reducible] instance (P : UnitaryBraidedRealization h) :
    UnitaryBraidedFusionCategory P.C :=
  { (inferInstance : UFC P.toUnitaryRealization.C) with
    braided := P.braiding
    braiding_unitary := Unitary.automatic_braiding }

def toBraidedRealization (P : UnitaryBraidedRealization h) : BraidedRealization ℂ h :=
  @BraidedRealization.mk _ _ _ _ _ _ h P.toRealization P.braiding

variable (h) in
def braidedSetoid : Setoid (UnitaryBraidedRealization.{u,v} h) :=
  (BraidedRealization.braidedSetoid ℂ h).comap toBraidedRealization

theorem braidedSetoid_iff (P Q : UnitaryBraidedRealization.{u,v} h) :
    (braidedSetoid h).r P Q ↔
      ∃ (F : P.C ⥤ Q.C) (_ : F.Braided), IsUnitaryMonoidalEquivalence F :=
  (BraidedRealization.braidedSetoid_iff P.toBraidedRealization Q.toBraidedRealization).trans
    (isBraidedEquivalent_iff_unitary (C := P.C) (D := Q.C))

end UnitaryBraidedRealization
end FusionTable
end CatLib
