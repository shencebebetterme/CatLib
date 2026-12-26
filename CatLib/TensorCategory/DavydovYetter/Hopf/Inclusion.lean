/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:06:01 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.CoregularIso
public import CatLib.TensorCategory.DavydovYetter.CoregularInclusion
public import CatLib.HopfAlgebra.FiniteModuleRep.CofreeFormula

/-! # The counit as a central inclusion and the induced morphism of complexes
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

/-- GHS Remark 4.14. This is the morphism with value the counit at one. -/
abbrev inclusion : K ⟶ coregularCoefficient k H := Bar.coregularUnit (E)

theorem inclusion_apply (x : k) (h : H) :
    (show D from (inclusion k H).f.hom.hom x) h = Coalgebra.counit («R» := k) h * x := by
  unfold inclusion
  erw [Bar.coregularUnit_f]
  exact cofreeAdjunction_apply k H (𝟙_ (C)) (𝟙_ (FGModuleCat.{u} k))
    (Bar.pushUnit (U)).hom.f x h

/-- The inclusion on cochains is postcomposition by the central morphism
after passage to the coregular coefficient. -/
abbrev forgetCochains : Bar.complex k (T) K K ⟶ Bar.complex k (P) J J :=
  Bar.fiberInclusion (E) k (T) (P)

theorem forgetCochains_injective (n : ℕ) :
    Function.Injective (fun t : Bar.term k (K) (K) n => (forgetCochains k H).f n t) :=
  Bar.fiberInclusion_injective (E) k (T) (P) n

/-- The resulting map on cohomology. -/
def forgetCohomology (n : ℕ) :
    (Bar.complex k (T) K K).homology n ⟶ (Bar.complex k (P) J J).homology n :=
  HomologicalComplex.homologyMap (forgetCochains k H) n

end CatLib.DavydovYetter.Hopf
