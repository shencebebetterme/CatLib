/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:22:34 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.CentralizerComplex
public import CatLib.TensorCategory.DavydovYetter.Hopf.Inclusion

/-! # Degree-one injectivity of the forgetful map (FGS Remark 5.3)
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra WithConv QuantumDouble HopfAlgebra
open scoped RingTheory.LinearMap
open HopfDouble
open scoped CatLib.FiniteVectorSpaces
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid finiteReverseDual
open YetterDrinfeld
local notation "Z" => RelativeCenter (𝟭 (FiniteModuleRep k H))
local notation "T" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "P" => finiteRelative k (forgetFinite k H)
local notation "R₁" => RelativeCenter (forgetFinite k H)
local notation "J₁" => 𝟙_ (Z)
local notation "J₂" => 𝟙_ (R₁)
local notation "d₁" => Bar.d k (T) (J₁) (J₁)
local notation "d₂" => Bar.d k (P) (J₂) (J₂)

omit [FiniteDimensional k H] in
theorem cartierD_zero : cartierD k H 0 = 0 := by
  exact ModuleCat.hom_ext (powerDelta_zero k H)

theorem fiberD_zero : d₂ 0 = 0 := by
  ext x : 2
  apply (fiberTensors k H (0+1)).injective
  change fiberTensors k H (0+1) (d₂ 0 x) = fiberTensors k H (0+1) 0
  rw [fiberTensors_d, powerDelta_zero, LinearMap.zero_apply, map_zero]

theorem identityD_zero : d₁ 0 = 0 := by
  ext x : 2
  apply (centralizerEquiv k H (0+1)).injective
  change centralizerEquiv k H (0+1) (d₁ 0 x) = centralizerEquiv k H (0+1) 0
  refine Eq.trans ?_ (centralizerEquiv k H (0+1)).toLinearMap.map_zero.symm
  apply Subtype.ext
  rw [centralizerEquiv_d, powerDelta_zero, LinearMap.zero_apply]
  rfl

theorem forgetCohomology_one_injective : Function.Injective (forgetCohomology k H 1) := by
  apply (ModuleCat.mono_iff_injective _).mp
  have : Mono ((forgetCochains k H).f 1) :=
    (ModuleCat.mono_iff_injective _).mpr (forgetCochains_injective k H 1)
  refine CochainOf.mono_of_zero_incoming (forgetCochains k H) 0 1
    (CochainComplex.prev_nat_succ 0) ?_
  exact (CochainOf.d_eq (d₂) (Bar.square k (P) (J₂) (J₂)) 0).trans (fiberD_zero k H)

theorem cartierInclusion_one_injective :
    Function.Injective (HomologicalComplex.homologyMap (cartierInclusion k H) 1) := by
  apply (ModuleCat.mono_iff_injective _).mp
  have : Mono ((cartierInclusion k H).f 1) :=
    (ModuleCat.mono_iff_injective _).mpr (cartierInclusion_injective k H 1)
  refine CochainOf.mono_of_zero_incoming (cartierInclusion k H) 0 1
    (CochainComplex.prev_nat_succ 0) ?_
  exact (CochainOf.d_eq (cartierD k H) (cartier_square k H) 0).trans (cartierD_zero k H)

end CatLib.DavydovYetter.Hopf
