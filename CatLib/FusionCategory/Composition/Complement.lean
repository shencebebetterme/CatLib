/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:04:00 +08:00
-/
module

public import CatLib.FusionCategory.Composition.Reduction
public import CatLib.FusionCategory.Center.LagrangianRank

/-! # Identification of both noncommuting reductions with the common complement -/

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

variable [Fintype (SimpleClass X.C)]
def complementEquivalence (S : ClosedSimpleClasses k X.C)
    (d : Disjoint (image j) S) (c : S ≤ (image j).centralizer)
    (dim : S.fpDim = fusionGlobalFPDim (C := X.C) k / (Nat.card G : ℝ)^2) :
    LinearBraidedEquivalence k S.Category (reduce j).C := by
  let := BraidedFusionCategory.ofExisting k S.Category
  let p : LinearBraidedEmbedding k S.Category X.C :=
    { F := S.property.ι, ff := S.property.fullyFaithfulι }
  have eq : FusionImage.classes k p.F p.ff = S := by
    apply le_antisymm <;> apply (property_le_iff ..).mp
    · intro V h
      obtain ⟨W,⟨e⟩⟩ := (FusionImage.property k p.F p.ff _).mp h
      exact S.property.prop_of_iso e W.property
    · exact fun V h => (FusionImage.property k p.F p.ff _).mpr ⟨⟨V,h⟩,⟨Iso.refl _⟩⟩
  let J := induce j p (by rwa [eq]) (by rwa [eq])
  let : J.F.IsEquivalence := FusionImage.isEquivalence_of_globalFPDim k J.F J.ff
    (dim.trans (reduce_dim j).symm)
  exact { equiv := J.F.asEquivalence, braided := J.braided, linear := J.linear,
          additive := J.additive }

variable [IsSimpleGroup G] [IsSimpleGroup L]

/-- The complement of the join maps equivalently to each of the two local categories. -/
def noncommuting (h : ¬ image j ≤ (image i).centralizer) :
    LinearBraidedEquivalence k (reduce j).C (reduce i).C := by
  let S := (image j ⊔ image i).centralizer
  have w := mt (le_centralizer_iff ..).mpr h
  have a : S = (image i ⊔ image j).centralizer := by unfold S; rw [sup_comm]
  let e := complementEquivalence j S (disjoint_complement j i h)
    (by unfold S; rw [centralizer_sup]; exact inf_le_left) (complement_dim j i X.nd h)
  let f := complementEquivalence i S (by rw [a]; exact disjoint_complement i j w)
    (by rw [a,centralizer_sup]; exact inf_le_left) (by rw [a]; exact complement_dim i j X.nd w)
  exact e.symm.trans f

end CatLib.FusionSeries
