/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:18:13 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.TraceVector
public import CatLib.FusionCategory.Obstruction.UnitarySchur
public import CatLib.FusionRing.Analysis.DiagonalRepresentation
public import CatLib.FusionRing.Analysis.DensityTest

/-! # Positivity of the diagonal for a unitary categorification

The diagonal is a compression of the transfer representation on
a tensor product in the center. This proves dual Young with constant
one for a fusion ring admitting a unitary categorification, including
when its algebra is noncommutative. See Liu–Palcoux–Wu, Propositions
3.5, 5.5, 5.18 and 7.6.
-/

@[expose] public section
noncomputable section
namespace CatLib.Categorification
open CategoryTheory Category MonoidalCategory FusionCenter CatLib.Unitary BasedRingData
open scoped Classical TensorProduct ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
variable {C I A : Type*} [Category* C] [UnitaryFusionCategory C]
  [Fintype I] [Ring A] {B : BasedRingData I A} (Q : Categorification B ℂ C)
local notation "K" => ℂ ⊗[ℤ] A
local notation "b" => B.basis.baseChange ℂ
local notation "t" => B.complexTrace

attribute [local irreducible] tensorOrbit functionalAction functionalInner

section
variable [Fintype (SimpleClass C)] (p : PivotalStructure C)
  (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ))
  {Z : Center C} (hZ : IsUnitaryCenter Z) (f : Z.1 ⟶ 𝟙_ C)
  (hf : ∀ x, functionalInner f (Q.functionalAction p Z x f) = B.complexTrace x)

include hp hZ hf in
theorem tensor_orbit_coefficient (i : I) (x y z w : K) :
    let := B.integralStar
    functionalInner (Q.tensorOrbit p Z f (x ⊗ₜ[ℂ] y))
      (Q.functionalAction p (Z ⊗ Z) (b i) (Q.tensorOrbit p Z f (z ⊗ₜ[ℂ] w))) =
        t (star x * b i * z) * t (star y * b i * w) / (B.fpDim (B.basis i) : ℂ) := by
  let := B.integralStar
  dsimp only
  have n : pivotalDimension ℂ p (Q.indices i).rep ≠ 0 := by
    rw [hp]
    exact Complex.ofReal_ne_zero.mpr (fusionFPDim_rep_pos ℂ _).ne'
  have a (u v : K) :
      functionalInner (Q.functionalAction p Z u f)
        (transfer p (Q.indices i).rep Z (Q.functionalAction p Z v f)) =
      t (star u * b i * v) := by
    rw [← Q.functionalAction_basis p Z i]
    exact Q.regular_coefficient p hp hZ f hf u (b i) v
  rw [Q.tensorOrbit_tmul p Z f x y,Q.tensorOrbit_tmul p Z f z w,
    Q.functionalAction_basis p (Z ⊗ Z) i]
  refine (transfer_cross_coefficient p Z Z _ n _ _ _ _).trans ?_
  rw [a x z,a y w,hp,Q.fpDim_basis]

end

theorem unitaryFusion_positiveDiagonal :
    let := B.integralStar
    let := complexStarModule (A := A)
    (B.fusionBialgebra Q.isUnital).PositiveDiagonal := by
  let := B.integralStar
  let := complexStarModule (A := A)
  let := Fintype.ofEquiv I Q.indices
  obtain ⟨p,⟨_,hp⟩,_⟩ := (pseudoUnitary C).existsUnique_positivePivot
  obtain ⟨Z,hZ,f,hf⟩ := Q.central_trace_vector p hp
  apply (B.fusionBialgebra Q.isUnital).positiveDiagonal_of_representation
    (Q.functionalAction p (Z ⊗ Z)) functionalInner (Q.tensorOrbit p Z f) functionalInner_add
  · intro i x y z w
    rw [B.fusionBialgebra_atom,B.fusionBialgebra_weight]
    exact Q.tensor_orbit_coefficient p hp hZ f hf i x y z w
  · intro x v
    exact (B.vectorState_square (Q.functionalAction p (Z ⊗ Z)) functionalInner
      functionalInner_star functionalInner_nonneg (Q.functionalAction_adjoint p hp
        (hZ.tensor hZ)) v).2 x

theorem unitaryFusion_dualYoung :
    let := B.integralStar
    let := complexStarModule (A := A)
    let : FiniteDimensional ℂ (ℂ ⊗[ℤ] A) := Module.Finite.of_basis (B.basis.baseChange ℂ)
    (B.fusionBialgebra Q.isUnital).DualYoung := by
  let := B.integralStar
  let := complexStarModule (A := A)
  let : FiniteDimensional ℂ (ℂ ⊗[ℤ] A) := Module.Finite.of_basis (B.basis.baseChange ℂ)
  exact (B.fusionBialgebra Q.isUnital).dualYoung_of_positiveDiagonal Q.unitaryFusion_positiveDiagonal

end CatLib.Categorification
