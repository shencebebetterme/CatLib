/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:50:48 +08:00
-/
module

public import CatLib.TensorCategory.CoendReconstruction.RingFiberPair
public import CatLib.TensorCategory.CoendReconstruction.Antipode
public import Mathlib.Algebra.Category.HopfAlgCat.Basic

/-! # Left duals, rigidity and the two antipode conventions (EGNO 5.4.1)

In the second correspondence Mathlib's Hopf algebras carry an antipode.
In the third correspondence the same antipode must also be invertible.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MatrixCoefficient
universe u

/-- EGNO left duals are Mathlib right duals, with evaluation X* ⊗ X ⟶ 𝟙. -/
structure LeftDualFiberPair (k : Type u) [Field k] extends RingFiberPair k where
  [duals : RightRigidCategory C]

/-- Both dualities are required in the tensor category case. -/
structure RigidFiberPair (k : Type u) [Field k] extends RingFiberPair k where
  [rigid : RigidCategory C]

/-- The invertibility requirement in Definition 5.3.10. -/
abbrev BijectiveHopfAlgebra (k : Type u) [Field k] :=
  {H : HopfAlgCat.{u} k // HasBijectiveAntipode k H}

attribute [local instance] RingFiberPair.coendExists RingFiberPair.finite

namespace LeftDualFiberPair
attribute [instance] duals
variable {k : Type u} [Field k]

instance : Setoid (LeftDualFiberPair k) := Setoid.comap toRingFiberPair inferInstance

abbrev Classes (k : Type u) [Field k] := Quotient (inferInstance : Setoid (LeftDualFiberPair k))

abbrev HopfClasses (k : Type u) [Field k] := Quotient (isIsomorphicSetoid (HopfAlgCat.{u} k))

/-- The coend with antipode, without an inverse-antipode assumption. -/
def coendHopf (P : LeftDualFiberPair k) : HopfAlgCat.{u} k :=
  HopfAlgCat.of k (Coend P.F)

theorem coendHopf_congr {P Q : LeftDualFiberPair k} (h : P ≈ Q) :
    IsIsomorphic P.coendHopf Q.coendHopf := by
  obtain ⟨i⟩ := RingFiberPair.coendBialgebra_congr (P := P.toRingFiberPair)
    (Q := Q.toRingFiberPair) h
  exact ⟨i.toBialgEquiv.toHopfAlgIso⟩

end LeftDualFiberPair

namespace RigidFiberPair
attribute [instance] rigid
variable {k : Type u} [Field k]

instance tensorCategory (P : RigidFiberPair k) : IsTensorCategory k P.C where
  unit_scalars := RingCategory.unit_scalars (k := k)

instance : Setoid (RigidFiberPair k) := Setoid.comap toRingFiberPair inferInstance

abbrev Classes (k : Type u) [Field k] := Quotient (inferInstance : Setoid (RigidFiberPair k))

abbrev HopfClasses (k : Type u) [Field k] :=
  Quotient (Setoid.comap (Subtype.val : BijectiveHopfAlgebra k → HopfAlgCat.{u} k)
    (isIsomorphicSetoid _))

/-- The inverse antipode is defined using the other duality. -/
def coendHopf (P : RigidFiberPair k) : BijectiveHopfAlgebra k :=
  ⟨HopfAlgCat.of k (Coend P.F), hasBijectiveAntipode P.F⟩

theorem coendHopf_congr {P Q : RigidFiberPair k} (h : P ≈ Q) :
    IsIsomorphic P.coendHopf.val Q.coendHopf.val := by
  obtain ⟨i⟩ := RingFiberPair.coendBialgebra_congr (P := P.toRingFiberPair)
    (Q := Q.toRingFiberPair) h
  exact ⟨i.toBialgEquiv.toHopfAlgIso⟩

end RigidFiberPair
end CatLib
