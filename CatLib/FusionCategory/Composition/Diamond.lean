/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:12:40 +08:00
-/
module

public import CatLib.FusionCategory.Composition.Step
public import CatLib.FusionCategory.Composition.Interchange

/-! # Jordan–Hölder for maximal simple Tannakian reductions -/

@[expose] public section
noncomputable section
namespace CatLib.FusionSeries
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
open Tannaka FiniteGroupRepresentations ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 800000
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
variable {X Y : Witt.Model k} {L : Type u} [Group L] [Fintype L]
attribute [local instance] nonzero

variable (j : LinearBraidedEmbedding k (FDRep k G) X.C) (i : LinearBraidedEmbedding k (FDRep k L) X.C)

open Deequivariantization LocalModules
set_option synthInstance.maxSize 4096

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

theorem diamonds : Diamonds (Step (k := k)) := by
  intro U V W a b first second
  let := SimpleClass.fintype k U.C
  cases first with
  | rep p E =>
    cases second with
    | rep q F =>
      by_cases h : image p ≤ (image q).centralizer
      · by_cases eq : image p = image q
        · exact .inl ⟨factor_eq.mpr (same_group p q eq),
            equivalent (X := V) (Y := W) ((E.symm.trans (same p q eq)).trans F)⟩
        have d := (image_atom p).disjoint_of_ne (image_atom q) eq
        obtain ⟨r,s,⟨t⟩⟩ := interchange p q d ((le_centralizer_iff ..).mp h)
        exact .inr ⟨reduce s,
          Step.rep (post r E) ((transport r E).symm.trans t),
          Step.rep (post s F) (transport s F).symm⟩
      · exact .inl ⟨factor_eq.mpr (pair_group p q U.nd h),
          equivalent (X := V) (Y := W) ((E.symm.trans (noncommuting p q h)).trans F)⟩

/-- Every finite maximal reduction of a nondegenerate braided category
has the same multiset of isomorphism classes of simple group factors. -/
theorem jordan_holder {s t : Multiset Factor.{u}} (p : Path Step X s) (q : Path Step X t) :
    s = t := p.unique diamonds q

theorem invariant {s t : Multiset Factor.{u}} (e : LinearBraidedEquivalence k X.C Y.C)
    (p : Path Step X s) (q : Path Step Y t) : s = t :=
  jordan_holder (p.transfer (equivalent (X := X) (Y := Y) e)) q

end CatLib.FusionSeries
