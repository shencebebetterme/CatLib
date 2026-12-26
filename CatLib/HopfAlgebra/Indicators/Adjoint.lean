/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:21:05 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.FusionCategory.Indicators.AdjointDrinfeld
public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.ClassMap
public import CatLib.HopfAlgebra.Indicators.Coordinates

/-! # The pivotal adjoint representation of a finite-dimensional Hopf algebra -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator.Adjoint
open CategoryTheory MonoidalCategory HopfAlgebra Coalgebra FiniteModuleRep QuantumDouble
open FusionCenter FusionCenter.PivotalPair LeftCoideal HigherIndicator
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
local notation "S" => antipode k (A := H)
local notation "Δ" => comul (R := k) (A := H)

def collapse : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
  LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ
    TensorProduct.map (S ∘ₗ S) (LinearMap.mul' k H ∘ₗ (S).rTensor H)

/-- Apply the adjoint action of the antipode on the first tensor factor. -/
def contractionMap : H ⊗[k] H →ₗ[k] H :=
  collapse ∘ₗ (TensorProduct.assoc k H H H).toLinearMap ∘ₗ (Δ).rTensor H

theorem contraction_tmul (x y : H) :
    contractionMap (x ⊗ₜ[k] y) = adjointAverage (ℛ k (S x)) y := by
  let f := LinearMap.mul' k H ∘ₗ (LinearMap.mulLeft k y ∘ₗ S).lTensor H
  have e : adjointAverage (ℛ k (S x)) y = f (Δ (S x)) := by
    rw [← (ℛ k (S x)).eq,map_sum]
    rfl
  rw [e,show Δ (S x) = TensorProduct.map S S ((TensorProduct.comm k H H) (Δ x)) from
    LinearMap.congr_fun comul_antipode_reverse x]
  simp only [contractionMap,LinearMap.comp_apply,LinearMap.rTensor_tmul]
  generalize Δ x = t
  induction t with
  | tmul a b => exact mul_assoc _ _ _
  | add a b ha hb => simp only [TensorProduct.add_tmul,map_add,ha,hb]

theorem contraction_comul (x : H) : contractionMap (Δ x) = S (S x) := by
  simp only [contractionMap,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,coassoc_apply]
  have e : collapse ∘ₗ (Δ).lTensor H =
      (S ∘ₗ S) ∘ₗ (TensorProduct.rid k H).toLinearMap ∘ₗ
        (counit (R := k) (A := H)).lTensor H := by
    refine TensorProduct.ext' fun b c => ?_
    simp [collapse,mul_antipode_rTensor_comul_apply,← Algebra.smul_def]
  change (collapse ∘ₗ (Δ).lTensor H) (Δ x) = _
  rw [e]
  simp [lTensor_counit_comul]

variable [FiniteDimensional k H]
local notation "C" => FiniteModuleRep k H
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid

variable {I : FiniteModuleRep k H ⥤ Center (FiniteModuleRep k H)} (a : Center.forget _ ⊣ I)
local notation "Z" => I.obj (𝟙_ (C))
local notation "p" => a.counit.app (𝟙_ (C))

/-- Coordinates obtained by contracting the coaction with the counit of coinduction. -/
def coordinates : (Z).1.V ≃ₗ[k] H :=
  LinearEquiv.ofBijective (classMap («Z» := Z) (p))
    (coord_bijective k H a (𝟙_ (C)) (LinearEquiv.refl k k))

theorem action (z : (Z).1.V) (h : H) :
    coordinates a ((Z).1.ρ h z) = adjointAverage (ℛ k h) (coordinates a z) :=
  classMap_action («Z» := Z) (p) z h

theorem coproduct (z : (Z).1.V) :
    Δ (coordinates a z) =
      TensorProduct.map LinearMap.id (coordinates a).toLinearMap (coaction k H (Z) z) :=
  classMap_comul («Z» := Z) (p) z

/-- Under the coordinates of coinduction, the pivotal structure is the square
of the antipode composed with the canonical vector-space bidual map. -/
theorem pivotal (z : (Z).1.V) (q : Module.Dual k H) :
    (show Module.Dual k (Module.Dual k (Z).1.V) from
      (adjoint a).lift.hom.hom.hom z) (q ∘ₗ (coordinates a).toLinearMap) =
        q (S (S (coordinates a z))) := by
  let f := q ∘ₗ (coordinates a).toLinearMap
  rw [adjoint_drinfeld,← contraction_comul,coproduct]
  have e := congrArg (fun g : (Z).1 ⊗ (Z).1ᘁ ⟶ 𝟙_ (C) =>
    g.hom.hom (z ⊗ₜ[k] f)) (centerDrinfeld_evaluation (Z))
  refine e.trans ?_
  change _root_.contractLeft k (Z).1.V ((((Z).2.β (dual (Z).1)).hom.hom.hom) (z ⊗ₜ[k] f)) = _
  rw [beta_apply]
  generalize coaction k H (Z) z = t
  induction t with
  | tmul h w =>
    change q (coordinates a ((Z).1.ρ (S h) w)) = q (contractionMap (h ⊗ₜ[k] coordinates a w))
    rw [action,contraction_tmul]
  | add b c hb hc => simp only [map_add,hb,hc]

end CatLib.HopfIndicator.Adjoint
