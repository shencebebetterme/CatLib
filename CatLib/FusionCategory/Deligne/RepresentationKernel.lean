/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 22:40:49 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.KernelExamples
public import CatLib.TensorCategory.Factorization.SchemeKernels
public import CatLib.HopfAlgebra.LarsonRadfordCriterion
public import CatLib.HopfAlgebra.FiniteModuleRep.SemisimpleBlocks
public import CatLib.HopfAlgebra.PrimeDimensionLemmas
public import CatLib.HopfAlgebra.Functions.SubgroupCocycle
public import CatLib.HopfAlgebra.Functions.EvaluationBasis

/-! # Gelaki Example 4.3(i) in coordinates on the finite group -/

@[expose] public section
noncomputable section
namespace CatLib.CoordinateCocycle
open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open RelativeSequence FiniteTensorCategory FiniteModuleRep
open scoped RingTheory.LinearMap FiniteFunctions
attribute [local instance] Abelian.hasFiniteBiproducts Bimodule.linearModuleCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4600
set_option quotPrecheck false
universe u
variable {k A B : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [CommRing B]
    [HopfAlgebra k A] [HopfAlgebra k B] [FiniteDimensional k A] [FiniteDimensional k B]
local notation "R" => FiniteModuleRep k A
local notation "D" => WithConv (Module.Dual k A)
local notation "K" => FiniteModuleRep k (D)
attribute [local instance] QuantumDouble.dualHopfAlgebra Standard.finDual

omit [IsAlgClosed k] in
theorem semisimple_pair (k A : Type u) [Field k] [CharZero k] [CommRing A] [HopfAlgebra k A]
    [FiniteDimensional k A] :
    IsSemisimpleRing A ∧ IsSemisimpleRing (WithConv (Module.Dual k A)) := by
  obtain ⟨a,b⟩ := IntegralPairing.semisimple_pair_of_involutive k A
    (PrimeDimension.antipode_sq_of_commute k A fun _ _ => Commute.all _ _)
  let : IsArtinianRing (WithConv (Module.Dual k A)) := IsArtinianRing.of_finite k _
  exact ⟨a,IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
    ((cosemisimple_iff_jacobson_eq_bot k A).mp b)⟩

variable (f : A →ₐc[k] B) (ψ : (QuasiBialgebra.ofBialgebra k B).Twist)
    (d : boundary (ψ.J⁻¹) = 1)
local notation "T" => (subgroupCocycle f ψ d).ordinaryAlgebra rfl
local notation "U" => Standard.convolution k A

/-- The fusion dual of any such extension has the bimodule factor
C(G,1,L,ψ) followed by the original quotient. -/
def FusionExtensions : Prop :=
    letI := (semisimple_pair k A).1
    letI := (semisimple_pair k A).2
    letI := semisimpleFusion k A
    letI := semisimpleFusion k (D)
    MixedAt k (U) (T) (Standard.convolutionMorita k A)

theorem fusion_representation (hf : Function.Surjective f) : FusionExtensions f ψ d := by
  let := (semisimple_pair k A).1
  let := (semisimple_pair k A).2
  let := semisimpleFusion k A
  let := semisimpleFusion k (D)
  let := Standard.simple_convolution k A
  let := (subgroupCocycle f ψ d).ordinary_simple rfl hf
  exact mixed_at k (U) (T) (Standard.convolutionMorita k A)

section
open FiniteFunctions
variable {G : Type u} [Group G] [Finite G] (L : Subgroup G)
    (χ : L → L → kˣ) (l : ∀ g, χ 1 g = 1) (r : ∀ g, χ g 1 = 1)
    (c : ∀ x y z, associatorCoboundary χ x y z = 1)

/-- Gelaki Example 4.3(i) with ordinary finite group data. Both group
algebras use convolution of linear functionals on the function algebra. -/
theorem group_kernel :
    FusionExtensions (restrictSubgroup k L) (cochainTwist χ l r) (cochain_boundary χ l r c) :=
  fusion_representation (restrictSubgroup k L) (cochainTwist χ l r) (cochain_boundary χ l r c)
    (restrictSubgroup_surjective k L)

end
end CatLib.CoordinateCocycle
