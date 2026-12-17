/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:42:27 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.QuarticPositiveMeasure
public import CatLib.Classification.RankFour.FortyTwistMass
public import CatLib.NumberTheory.BiquadraticIndicatorIntersection
public import CatLib.NumberTheory.TwistPowerProjection

/-! # The periodic twist bound over ℚ(√2, √5) -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory CatLib FusionCenter SelfDualSphericalization IntermediateField
open scoped Classical IntermediateField
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Over the exceptional quartic field the unsquared indicators at orders
divisible by neither five nor eight give the two-atom bound of §3. -/
theorem quartic_periodic_moment_budget (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯=4)
    (ns : ¬AdmitsSphericalStructure C)
    (field : signedDimensionField sd=adjoin ℚ {(Real.sqrt 2:ℂ),(Real.sqrt 5:ℂ)}) :
    5*(reciprocalSquareMoment (tensorCasimirPolynomial (ordinaryTensor e))).re +
      4*(reciprocalSquareMoment (tensorCasimirPolynomial (signedTensor sd e))).re ≤ 15/4 := by
  classical
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses sd)
  let := fusionCategory_center ℂ (Cover sd)
  let : Finite (SimpleClass (Center (Cover sd))) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center (Cover sd)))
  obtain ⟨n,w,z,pos,torsion,mass,plus,minus,mom⟩ := quartic_positive_twist_measure sd e degree ns
  obtain ⟨W,Z,nonneg,order,mass_le,posAtom,negAtom,projected⟩ :=
    project_forty_twists w z pos torsion (fun k hk five eight => mom k hk (by
      rw [field]
      exact biquadratic_indicator_intersection five eight))
  have bound := forty_twist_atom_bound W Z nonneg order (mass_le.trans_eq mass) projected
  rw [posAtom,negAtom] at bound
  linarith only [plus,minus,bound]

end CatLib.RankFour
