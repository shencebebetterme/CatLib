/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:13:05 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.ResolutionIndependence

/-! # Pulling classes back by maps of relative resolutions

Any chain map extending a map of the augmentations computes the
contravariant map, by its interpretation as a lift in degree zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.Augmented
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [Abelian C]

variable {D : Type*} [Category* D] {U : C ⥤ D}
  [U.PreservesEpimorphisms] [U.PreservesMonomorphisms] {P Q : Augmented C}
  (k : Type*) [CommRing k] [Linear k C] (hP : P.Resolves U) (hQ : Q.Resolves U)
  {Y : C} {n : ℕ}

theorem pull_classOf (a : ∀ j, P.obj j ⟶ Q.obj j)
    (ha : ∀ j, a (j+1) ≫ Q.d j = P.d j ≫ a j)
    (f : Q.cocycles k Y n) (g : P.cocycles k Y n)
    (h : a (n+1) ≫ f.val = g.val) :
    pull k hP hQ (a 0) Y n (Q.classOf k Y n f) = P.classOf k Y n g := by
  let l : P.Lifting Q 0 (P.d 0 ≫ a 0) :=
    { map := fun j => P.castTerm (Nat.zero_add j) ≫ a (j+1)
      start := by rw [assoc, ha]; exact id_comp _
      step := fun j => by rw [P.d_castTerm_assoc, assoc, ha] }
  rw [pull_apply, zeroClass_apply, yoneda_classOf k hP hQ _ _ l]
  apply regrade_class
  change (P.castTerm (Nat.zero_add n) ≫ a (n+1)) ≫ f.val = _
  rw [assoc, h]

end CatLib.Augmented
