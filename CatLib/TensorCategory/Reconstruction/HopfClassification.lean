/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:36:39 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Classification
public import CatLib.TensorCategory.Reconstruction.HopfAlgebra
public import CatLib.HopfAlgebra.FiniteAntipode
public import CatLib.HopfAlgebra.FiniteModuleRep.InverseDual
public import CatLib.HopfAlgebra.Transport

/-! # Reconstruction of finite-dimensional Hopf algebras

EGNO 5.3.12 is the restriction of 5.2.3 to rigid categories and invertible
antipodes. An isomorphism of bialgebras automatically respects antipodes.
The inverse laws therefore descend from the same two comparisons as in 5.2.3.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
universe w

/-- A finite ring category with a fiber functor and both kinds of duals.
Its tensor category axioms follow from the ring category axioms and rigidity. -/
structure TensorFiberPair (k : Type w) [Field k] extends FiberPair k where
  [rigid : RigidCategory C]

/-- EGNO's Hopf convention includes invertibility. In finite dimension
Proposition 5.3.15 supplies it, without an extra assumption on the input. -/
structure FiniteHopfAlgebra (k : Type w) [Field k] where
  A : Type w
  [ring : Ring A]
  [hopf : HopfAlgebra k A]
  [finite : FiniteDimensional k A]

namespace FiniteHopfAlgebra
attribute [instance] ring hopf finite
variable {k : Type w} [Field k]

theorem antipode_bijective (H : FiniteHopfAlgebra k) : HasBijectiveAntipode k H.A :=
  finite_antipode_bijective k H.A

def toFiniteBialgebra (H : FiniteHopfAlgebra k) : FiniteBialgebra k where
  A := H.A

/-- By uniqueness of antipodes, bialgebra isomorphisms are precisely
Hopf isomorphisms here. -/
instance : Setoid (FiniteHopfAlgebra k) := Setoid.comap toFiniteBialgebra inferInstance

abbrev Classes (k : Type w) [Field k] := Quotient (inferInstance : Setoid (FiniteHopfAlgebra k))

/-- The action on the dual uses the antipode and its inverse. -/
def representations (H : FiniteHopfAlgebra k) : TensorFiberPair k where
  toFiberPair := H.toFiniteBialgebra.representations
  rigid := FiniteModuleRep.rigidCategory (k := k) (A := H.A) H.antipode_bijective

theorem representations_congr {H K : FiniteHopfAlgebra k} (h : H ≈ K) :
    H.toFiniteBialgebra.representations ≈ K.toFiniteBialgebra.representations :=
  FiniteBialgebra.representations_congr h

end FiniteHopfAlgebra

namespace TensorFiberPair
attribute [instance] rigid
variable {k : Type w} [Field k]

instance tensorCategory (P : TensorFiberPair k) : IsTensorCategory k P.C where
  unit_scalars := RingCategory.unit_scalars (k := k)

instance : Setoid (TensorFiberPair k) := Setoid.comap toFiberPair inferInstance

abbrev Classes (k : Type w) [Field k] := Quotient (inferInstance : Setoid (TensorFiberPair k))

/-- Use the antipode of 5.3.1 on the endomorphism algebra before choosing
its small representative. -/
@[instance_reducible] def hopf (P : TensorFiberPair k) : HopfAlgebra k (End P.F) :=
  FiberEnd.hopfOfFiberFunctor k P.F P.fiber

attribute [local instance] hopf

theorem antipode_bijective (P : TensorFiberPair k) : HasBijectiveAntipode k (End P.F) := by
  let := P.toFiberPair.endFinite
  exact finite_antipode_bijective k (End P.F)

/-- The underlying bialgebra map is definitionally the map in 5.2.3. -/
def endHopfAlgebra (P : TensorFiberPair k) : FiniteHopfAlgebra k where
  A := P.endBialgebra.A
  hopf := transportHopfAlgebra P.endEquiv

theorem endHopfAlgebra_congr {P Q : TensorFiberPair k} (h : P ≈ Q) :
    P.endHopfAlgebra ≈ Q.endHopfAlgebra :=
  FiberPair.endBialgebra_congr (P := P.toFiberPair) (Q := Q.toFiberPair) h

/-- EGNO Theorem 5.3.12. The two assignments give a bijection, with the
chosen fiber functor identified by a monoidal natural isomorphism. -/
def classification (k : Type w) [Field k] : Classes k ≃ FiniteHopfAlgebra.Classes k where
  toFun := Quotient.map endHopfAlgebra (fun _ _ => endHopfAlgebra_congr)
  invFun := Quotient.map FiniteHopfAlgebra.representations
    (fun _ _ => FiniteHopfAlgebra.representations_congr)
  left_inv := Quotient.ind fun P => Quotient.sound P.toFiberPair.representations_endBialgebra
  right_inv := Quotient.ind fun H => Quotient.sound H.toFiniteBialgebra.endBialgebra_representations

@[simp] theorem classification_mk (P : TensorFiberPair k) :
    classification k ⟦P⟧ = ⟦P.endHopfAlgebra⟧ := rfl

@[simp] theorem classification_symm_mk (H : FiniteHopfAlgebra k) :
    (classification k).symm ⟦H⟧ = ⟦H.representations⟧ := rfl

end TensorFiberPair
end CatLib
