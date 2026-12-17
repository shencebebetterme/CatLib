/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:31:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Orientation
public import CatLib.FusionCategory.Frobenius.VacuumCharacter

/-! # Consistent cups and caps on the simple representatives -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates.Pairings
open CategoryTheory MonoidalCategory FusionCenter FusionMultiplicity FusionMultiplicity.Rules FusionTree
open scoped Classical
attribute [local instance] RigidForm.fusion RigidForm.rigid line_simple
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} (P : N.RigidForm ℂ)

theorem dual_eq (i j : I) (e : j = P.dual i) : i = P.dual j := by rw [e,P.invol]

@[instance_reducible] def seed (i j : I) (e : j = P.dual i) :
    ExactPairing (P.line i) (P.line j) :=
  if u : i = N.unit ∧ j = N.unit then by
    obtain ⟨u,v⟩ := u
    subst i j
    exact exactPairingUnit
  else by
    subst j
    exact P.data.exactPairingOfVacuum i (P.dual i) (P.uniqueVac i)
      (P.invertible i).ne_zero (P.snake i)

variable [BraidedCategory P.Space] (r : RibbonStructure P.Space)

@[instance_reducible] def choosePair (i j : I) (e : j = P.dual i) :
    ExactPairing (P.line i) (P.line j) :=
  if Fintype.equivFin I i ≤ Fintype.equivFin I j then seed P i j e
  else Orientation.reverse r (seed P j i (dual_eq P i j e))

@[instance_reducible] def oriented : Pairings P := fun i => choosePair P r i (P.dual i) rfl

theorem atDual_oriented (i j : I) (e : j = P.dual i) :
    atDual P (oriented P r) i j e = choosePair P r i j e := by subst j; rfl

theorem compatible (i j : I) (e : j = P.dual i) :
    Orientation.Compatible r (choosePair P r i j e)
      (choosePair P r j i (dual_eq P i j e)) := by
  rcases lt_trichotomy (Fintype.equivFin I i) (Fintype.equivFin I j) with h|h|h
  · rw [choosePair,ite_eq_left h.le,choosePair,ite_eq_right h.not_ge]
    exact Orientation.compatible_reverse r _
  · have h' := (Fintype.equivFin I).injective h
    subst h'
    exact Orientation.compatible_self (X := P.line i) r (choosePair P r i i e)
  · rw [choosePair,ite_eq_right h.not_ge,choosePair,ite_eq_left h.le]
    exact Orientation.Compatible.symm r (Orientation.compatible_reverse r _)

def Normalized (q : Pairings P) : Prop :=
  atDual P q N.unit N.unit (Vacuum.dual_unit P).symm = exactPairingUnit ∧
  ∀ i j (e : j = P.dual i), Orientation.Compatible r (atDual P q i j e)
    (atDual P q j i (dual_eq P i j e))

theorem normalized : Normalized P r (oriented P r) := by
  constructor
  · rw [atDual_oriented,choosePair,ite_eq_left le_rfl,seed,dite_eq_left ⟨rfl,rfl⟩]
  · intro i j e
    rw [atDual_oriented,atDual_oriented]
    exact compatible P r i j e

end CatLib.Frobenius.BraidCoordinates.Pairings
