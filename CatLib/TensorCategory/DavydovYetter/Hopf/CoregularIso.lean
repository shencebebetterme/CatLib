/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:49:48 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.Formula
public import CatLib.TensorCategory.DavydovYetter.RelativeExt

/-! # The coregular comparison of GHS Theorem 4.11
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra
local notation "U" => forgetFinite k H
local notation "L" => regular k H
open Module QuantumDouble WithConv HopfAlgebra
open scoped RingTheory.LinearMap
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local notation "J" => 𝟙_ (RelativeCenter (forgetFinite k H))
local notation "D" => Module.Dual k H
local notation "Q" => coregular k H

open HopfDouble
open scoped CatLib.FiniteVectorSpaces
local notation "R" => RelativeCenter (𝟭 (FiniteModuleRep k H))
local notation "C" => FiniteModuleRep k H
local notation "P" => finiteRelative k (forgetFinite k H)
local notation "T" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "E" => Sigma.snd (cofreeAdjunction k H)
local notation "K" => 𝟙_ (RelativeCenter (𝟭 (FiniteModuleRep k H)))

/-- The coregular coefficient, presented in the relative center of the identity. -/
abbrev coregularCoefficient : R := (RelativeCenter.restrict (𝟭 (C))).obj (Q)

/-- The central bar complexes of the fiber functor and the identity
with the nontrivial coregular coefficient are isomorphic. -/
def coregularBarIso :
    CatLib.Bar.complex (Bar.comonad (P)).ε J k J ≅
      CatLib.Bar.complex (Bar.comonad (T)).ε K k (coregularCoefficient k H) :=
  (CatLib.Bar.bifunctor (Bar.comonad (P)).ε k).mapIso
      (Iso.prod (Bar.pushUnit (U)).op (Iso.refl (J))) ≪≫
    (Bar.barAdjunctionIso k (E) (P) (T) (K) (J)).symm

/-- GHS, corollary to Theorem 4.11, for the actual multilinear complexes. -/
def coregularIso :
    Bar.complex k (P) J J ≅ Bar.complex k (T) K (coregularCoefficient k H) :=
  Bar.coregularIso k (E) (P) (T)

def coregularEquiv (n : ℕ) :
    (Bar.complex k (P) J J).homology n ≃ₗ[k]
      (Bar.complex k (T) K (coregularCoefficient k H)).homology n :=
  Bar.coregularEquiv k (E) (P) (T) n

end CatLib.DavydovYetter.Hopf
