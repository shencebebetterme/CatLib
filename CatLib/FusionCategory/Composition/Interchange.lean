/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:09:53 +08:00
-/
module

public import CatLib.FusionCategory.Composition.Transport
public import CatLib.FusionCategory.Witt.GluingBoth

/-! # Interchanging reductions by two disjoint commuting Tannakian subcategories -/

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

set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
open scoped CategoryTheory.Obj
variable [Fintype (SimpleClass X.C)]

/-- The second regular algebra, induced freely through the first reduction,
flattens to an algebra with carrier the tensor product of the regular objects. -/
theorem twice (d : Disjoint (image j) (image i)) (c : image i ≤ (image j).centralizer) :
    ∃ (q : LinearBraidedEmbedding k (FDRep k L) (reduce j).C)
      (A : Mon X.C) (h : IsConnectedEtaleAlgebraObject k A.X),
      (image j ⊔ image i).property A.X ∧ fusionFPDim k A.X = (image j ⊔ image i).fpDim ∧
      Nonempty (LinearBraidedEquivalence k (reduce q).C (cond X A h).C) := by
  let q := induce j i d c
  let T := (algebra j.F).X
  have a : IsConnectedEtaleAlgebraObject k T := etale j
  let := a.1.1
  let := LocalModules.braidedFusion k T a
  let := (LocalModules.braidedFusion k T a).rigid
  let R : Mon (LocalModules T) := algebra q.F
  have b : IsConnectedEtaleAlgebraObject k R.X := etale q
  let := b.1.1
  let B := CommMon.mk R.X
  let U := (ambientAlgebra T).obj B
  have u : IsConnectedEtaleAlgebraObject k U.X :=
    (ambientAlgebra_connectedEtale_iff k T a.1.2 B).mpr b
  refine ⟨q,U.toMon,u,?_,?_,⟨LocalModules.sequentialLinearEquivalence T B k⟩⟩
  · change (image j ⊔ image i).property ((algebra i.F).X ⊗ (algebra j.F).X)
    exact ObjectProperty.prop_tensor
      ((property_le_iff _ (image j ⊔ image i)).mpr le_sup_right _ (image_mem i (functionAlgebra k L).X))
      ((property_le_iff _ (image j ⊔ image i)).mpr le_sup_left _ (image_mem j (functionAlgebra k G).X))
  · have dim := (image j).fpDim_mul_eq_sup_mul_inf (image i)
    rw [d.eq_bot,bottom_eq_trivial,fpDim_trivial,mul_one,image_dim,image_dim] at dim
    change fusionFPDim k ((algebra i.F).X ⊗ (algebra j.F).X) = _
    rw [fusionFPDim_tensor,regular_dim,regular_dim,mul_comm,dim]

/-- The square of local module categories commutes up to braided equivalence. -/
theorem interchange (d : Disjoint (image j) (image i)) (c : image i ≤ (image j).centralizer) :
    ∃ (q : LinearBraidedEmbedding k (FDRep k L) (reduce j).C)
      (p : LinearBraidedEmbedding k (FDRep k G) (reduce i).C),
      Nonempty (LinearBraidedEquivalence k (reduce q).C (reduce p).C) := by
  have w := (le_centralizer_iff ..).mp c
  obtain ⟨q,A,a,ma,da,⟨E⟩⟩ := twice j i d c
  obtain ⟨p,B,b,mb,db,⟨F⟩⟩ := twice i j d.symm w
  rw [sup_comm] at mb db
  obtain ⟨r⟩ := full_algebra_unique _ ((image_even j).sup (image_even i) w)
    A B a b ma mb da db
  exact ⟨q,p,⟨(E.trans (isoChange (X := X) A B a b r.symm)).trans F.symm⟩⟩

end CatLib.FusionSeries
