/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:18:30 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.BraidedStabilizer
public import CatLib.GroupTheory.OrbitFiber

/-! # Forgetting labels and extra tensor structure

The actions on marked realizations give commuting squares for forgetting
a braiding, a ribbon, or both. Holding the underlying marked class and the
unmarked structured class fixed leaves the cosets of one group of liftable
permutations in the other.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
set_option backward.isDefEq.respectTransparency false
universe u v w
variable (k : Type w) [Field k] [IsAlgClosed k]
  {n : ℕ} {t : FusionTable n} {unit dual} (h : t.Laws unit dual)

namespace BraidedRealization

/-- Forget the braiding on both marked and unmarked classes. -/
def braidingSquare :
    IsOrbitProjection.Square t.automorphisms
      (forgetMarking.{u,v} k h) (Realization.forgetMarking.{u,v} k h) where
  source := markingProjection k h
  target := Realization.markingProjection k h
  upper := forgetMarkedBraiding k h
  lower := forgetBraiding k h
  equivariant := forgetMarkedBraiding_smul k h
  commutes := forgetBraiding_forgetMarking k h

variable {k h} (P : BraidedRealization.{u,v,w} k h)

/-- Markings of a braided class inducing the specified marked tensor class.
The index compares images on simple labels, even when the two actions
on simples are not faithful. -/
theorem card_braiding_lifts :
    Nat.card {a // forgetMarkedBraiding k h a =
        Quotient.mk (Realization.markedSetoid k h) P.toRealization ∧
      forgetMarking k h a = Quotient.mk (braidedSetoid k h) P} =
        P.labelHom.range.relIndex P.toRealization.labelHom.range := by
  rw [P.labelHom_range,P.toRealization.labelHom_range]
  exact (braidingSquare k h).card_jointFiber (Quotient.mk _ P)

end BraidedRealization

namespace RibbonRealization

/-- Forget only the twist, keeping the braiding fixed. -/
def ribbonSquare :
    IsOrbitProjection.Square t.automorphisms
      (forgetMarking.{u,v} k h) (BraidedRealization.forgetMarking.{u,v} k h) where
  source := markingProjection k h
  target := BraidedRealization.markingProjection k h
  upper := forgetMarkedRibbon k h
  lower := forgetRibbon k h
  equivariant := forgetMarkedRibbon_smul k h
  commutes := forgetRibbon_forgetMarking k h

/-- Forget the ribbon and the braiding in succession. -/
def tensorSquare :
    IsOrbitProjection.Square t.automorphisms
      (forgetMarking.{u,v} k h) (Realization.forgetMarking.{u,v} k h) :=
  (BraidedRealization.braidingSquare k h).comp (ribbonSquare k h)

variable {k h} (P : RibbonRealization.{u,v,w} k h)

/-- Markings of a ribbon class inducing the specified marked braided class. -/
theorem card_ribbon_lifts :
    Nat.card {a // forgetMarkedRibbon k h a =
        Quotient.mk (BraidedRealization.markedSetoid k h) P.toBraidedRealization ∧
      forgetMarking k h a = Quotient.mk (ribbonSetoid k h) P} =
        P.labelHom.range.relIndex P.toBraidedRealization.labelHom.range := by
  rw [P.labelHom_range,P.toBraidedRealization.labelHom_range]
  exact (ribbonSquare k h).card_jointFiber (Quotient.mk _ P)

/-- Markings of a ribbon class inducing the specified marked tensor class. -/
theorem card_tensor_lifts :
    Nat.card {a // BraidedRealization.forgetMarkedBraiding k h (forgetMarkedRibbon k h a) =
        Quotient.mk (Realization.markedSetoid k h) P.toRealization ∧
      forgetMarking k h a = Quotient.mk (ribbonSetoid k h) P} =
        P.labelHom.range.relIndex P.toRealization.labelHom.range := by
  rw [P.labelHom_range,P.toRealization.labelHom_range]
  exact (tensorSquare k h).card_jointFiber (Quotient.mk _ P)

end RibbonRealization
end CatLib.FusionTable
