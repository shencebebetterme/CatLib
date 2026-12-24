/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:15:44 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.CentralRows
public import CatLib.FusionCategory.Center.CentralWord

/-! # The trace vector and tensor products of matrix coefficients

Realise the regular trace of a unitary categorification as a vector
state on the space of functionals of a unitary object of its center.
Tensoring functionals multiplies arbitrary matrix coefficients of
the transfer up to the dimension of the simple label.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category MonoidalCategory FusionCenter CatLib.Unitary
open CStarCategory UnitaryMonoidalCategory
open scoped Classical ComplexOrder TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
variable {C I A : Type*} [Category* C] [UnitaryFusionCategory C]

namespace Unitary

theorem functionalInner_add {X : C} (f g h : X ⟶ 𝟙_ C) :
    functionalInner (f+g) h = functionalInner f h + functionalInner g h := by
  rw [← functionalInner_star h,map_add,star_add,functionalInner_star,functionalInner_star]

end Unitary

namespace Categorification
variable [Fintype (SimpleClass C)] [Fintype I] [Ring A] {B : BasedRingData I A}
  (Q : Categorification B ℂ C) (p : PivotalStructure C)
  (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ))
local notation "K" => ℂ ⊗[ℤ] A
local notation "b" => B.basis.baseChange ℂ
local notation "t" => B.complexTrace

include hp in
theorem central_trace_vector :
    ∃ Z : Center C, IsUnitaryCenter Z ∧ ∃ f : Z.1 ⟶ 𝟙_ C,
      ∀ x : K, functionalInner f (Q.functionalAction p Z x f) = t x := by
  have a : B.PositiveRow (fun i => t (b (B.dual i))) := by
    let := B.integralStar
    refine ⟨1,fun i => ?_⟩
    have h := B.trace_basis 1 (B.dual i)
    rw [one_mul,B.dual_involutive] at h
    rw [star_one,one_mul]
    exact h.symm
  obtain ⟨Z,hZ,f,hf⟩ := Q.positiveRow_central p hp a
  refine ⟨Z,hZ,f,fun x => ?_⟩
  have e (i : I) : functionalInner f (Q.functionalAction p Z (b i) f) = t (b i) := by
    rw [Q.functionalAction_basis]
    simpa only [B.dual_involutive i] using (hf (B.dual i)).symm
  rw [← (b).sum_repr x]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,e]

omit [Fintype I] in
def traceOrbit (Z : Center C) (f : Z.1 ⟶ 𝟙_ C) : K →ₗ[ℂ] (Z.1 ⟶ 𝟙_ C) :=
  (LinearMap.applyₗ f).comp (Q.functionalAction p Z).toLinearMap

omit [Fintype I] in
def tensorOrbit (Z : Center C) (f : Z.1 ⟶ 𝟙_ C) :
    (K) ⊗[ℂ] (K) →ₗ[ℂ] ((Z ⊗ Z : Center C).1 ⟶ 𝟙_ C) :=
  (TensorProduct.lift (functionalProduct Z.1 Z.1)).comp
    (TensorProduct.map (Q.traceOrbit p Z f) (Q.traceOrbit p Z f))

omit [Fintype I] in
theorem tensorOrbit_tmul (Z : Center C) (f : Z.1 ⟶ 𝟙_ C) (x y : K) :
    Q.tensorOrbit p Z f (x ⊗ₜ[ℂ] y) = tensorFunctional
      (Q.functionalAction p Z x f) (Q.functionalAction p Z y f) := by
  let L := TensorProduct.lift (functionalProduct Z.1 Z.1)
  exact (congrArg L (TensorProduct.map_tmul (Q.traceOrbit p Z f) (Q.traceOrbit p Z f) x y)).trans
    (TensorProduct.lift.tmul _ _)

include hp in
theorem regular_coefficient {Z : Center C} (hZ : IsUnitaryCenter Z) (f : Z.1 ⟶ 𝟙_ C)
    (hf : ∀ x, functionalInner f (Q.functionalAction p Z x f) = B.complexTrace x)
    (x y z : K) :
    let := B.integralStar
    functionalInner (Q.functionalAction p Z x f)
      (Q.functionalAction p Z y (Q.functionalAction p Z z f)) = t (star x*y*z) := by
  let := B.integralStar
  dsimp only
  rw [← hf,map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply]
  exact (B.adjoint_of_basis (Q.functionalAction p Z) functionalInner functionalInner_star
    (Q.functionalAction_adjoint p hp hZ) x f _).symm

end Categorification
end CatLib
