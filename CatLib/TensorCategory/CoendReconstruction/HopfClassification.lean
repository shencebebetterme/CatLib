/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:00:45 +08:00
-/
module

public import CatLib.TensorCategory.CoendReconstruction.Classification
public import CatLib.TensorCategory.CoendReconstruction.DualFiberPair
public import CatLib.HopfAlgebra.ComoduleTensor.Rigidity

/-! # The two Hopf correspondences of EGNO 5.4.1

The inverse constructions use the antipode on the dual vector space, and
the inverse antipode for the other dual. The identifications on classes
are precisely those of the bialgebra correspondence.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
universe u

namespace LeftDualFiberPair
variable {k : Type u} [Field k]

/-- Forgetting the antipode leaves the same comodule category. -/
def comodules (H : HopfAlgCat.{u} k) : LeftDualFiberPair k where
  toRingFiberPair := RingFiberPair.comodules (BialgCat.of k H)
  duals := inferInstanceAs (RightRigidCategory (FiniteRightComodule k H))

theorem comodules_congr {H K : HopfAlgCat.{u} k} (h : IsIsomorphic H K) :
    comodules H ≈ comodules K := by
  obtain ⟨i⟩ := h
  exact FiniteRightComodule.corestrict_fiberEquivalent k i.toHopfAlgEquiv

theorem comodules_coendHopf (P : LeftDualFiberPair k) : comodules P.coendHopf ≈ P :=
  P.toRingFiberPair.comodules_coendBialgebra

def coendComodulesIso (H : HopfAlgCat.{u} k) : (comodules H).coendHopf ≅ H := by
  let e : (comodules H).coendHopf ≃ₐc[k] H :=
    (RingFiberPair.coendComodulesIso (BialgCat.of k H)).toBialgEquiv
  exact e.toHopfAlgIso

/-- EGNO 5.4.1(2). Here the antipode need not be bijective. -/
def classification (k : Type u) [Field k] : Classes k ≃ HopfClasses k where
  toFun := Quotient.map coendHopf (fun _ _ => coendHopf_congr)
  invFun := Quotient.map comodules (fun _ _ => comodules_congr)
  left_inv := Quotient.ind fun P => Quotient.sound P.comodules_coendHopf
  right_inv := Quotient.ind fun H => Quotient.sound ⟨coendComodulesIso H⟩

end LeftDualFiberPair

namespace RigidFiberPair
variable {k : Type u} [Field k]

/-- Both duals on comodules come from the specified invertible antipode. -/
def comodules (H : BijectiveHopfAlgebra k) : RigidFiberPair k where
  toRingFiberPair := RingFiberPair.comodules (BialgCat.of k H.val)
  rigid := FiniteRightComodule.rigidCategory (k := k) (H := H.val) H.property

theorem comodules_congr {H K : BijectiveHopfAlgebra k} (h : IsIsomorphic H.val K.val) :
    comodules H ≈ comodules K :=
  LeftDualFiberPair.comodules_congr h

theorem comodules_coendHopf (P : RigidFiberPair k) : comodules P.coendHopf ≈ P :=
  P.toRingFiberPair.comodules_coendBialgebra

def coendComodulesIso (H : BijectiveHopfAlgebra k) : (comodules H).coendHopf.val ≅ H.val := by
  let e : (comodules H).coendHopf.val ≃ₐc[k] H.val :=
    (RingFiberPair.coendComodulesIso (BialgCat.of k H.val)).toBialgEquiv
  exact e.toHopfAlgIso

/-- EGNO 5.4.1(3). Both sides now impose EGNO's stronger condition. -/
def classification (k : Type u) [Field k] : Classes k ≃ HopfClasses k where
  toFun := Quotient.map coendHopf (fun _ _ => coendHopf_congr)
  invFun := Quotient.map comodules (fun _ _ => comodules_congr)
  left_inv := Quotient.ind fun P => Quotient.sound P.comodules_coendHopf
  right_inv := Quotient.ind fun H => Quotient.sound ⟨coendComodulesIso H⟩

end RigidFiberPair
end CatLib
