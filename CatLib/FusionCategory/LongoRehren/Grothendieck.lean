/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:50:19 +08:00
-/
module

public import CatLib.FusionCategory.LongoRehren.Convolution
public import CatLib.TensorCategory.Condensation.Subfactorizable
public import CatLib.FusionCategory.Obstruction.Schur
public import CatLib.TensorCategory.Semisimple.MarkedGrothendieckRing

/-! # Fourier identification of the Grothendieck algebra

Liu–Palcoux–Wu, Proposition 7.4. Use any finite enumeration of the
simple labels. The normalized convolution on the endomorphism algebra
has the original fusion coefficients in the dimension-scaled basis.
-/

@[expose] public section
noncomputable section
namespace CatLib.LongoRehren
open CategoryTheory Category MonoidalCategory Limits
open CStarCategory UnitaryMonoidalCategory QuantumSchur Finset
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
universe v u
variable {C : Type u} [Category.{v} C] [UnitaryFusionCategory C]

attribute [local instance] cstar algebra
variable {I K : Type*} [Fintype I] [Ring K] {B : BasedRingData I K}
    (Q : Categorification B ℂ C) {J : Type} [Fintype J] (e : J ≃ I)
local notation "R" => e.trans Q.indices
local notation "E" => Coordinates.relabel (coordinates R) e

theorem schur_eq (x y : I → ℂ) :
    (B.fourier Q.isUnital).symm (B.fourier Q.isUnital x * B.fourier Q.isUnital y) =
      (E).eval.symm (convolution ((E).eval x) ((E).eval y)) := by
  funext z
  obtain ⟨k,rfl⟩ := e.surjective z
  rw [Coordinates.symm_relabel,Coordinates.eval_relabel,Coordinates.eval_relabel,
    convolution_entry,B.fourier_symm_apply,B.complex_mul_coeff,Finset.sum_div]
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div,← Equiv.sum_comp e]
  refine sum_congr rfl fun j _ => ?_
  simp only [B.fourier_coeff,Q.fpDim_basis,Q.coeff_eq_finrank ℂ,Int.cast_natCast,
    Equiv.trans_apply,Function.comp_apply]
  ring

/-- The star algebra equivalence, its intertwining relation and both
trace identities, with isometric inclusion of the unit summand. -/
def grothendieckModel :
    let := B.integralStar
    let := BasedRingData.complexStarModule (A := K)
    Model E (scalarUnit C) (frobenius R) (B.fusionBialgebra Q.isUnital) := by
  let := B.integralStar
  let := BasedRingData.complexStarModule (A := K)
  apply modelOfConvolution
  · change dagger (counit R) ≫ dagger (dagger (counit R)) = _
    rw [DaggerCategory.dagger_dagger,unit_isometry]
  exact schur_eq Q e

end CatLib.LongoRehren

namespace CatLib.Categorification
open CategoryTheory LongoRehren
open scoped Classical
universe v u
variable {C : Type u} [Category.{v} C] [UnitaryFusionCategory C]
    {I K : Type*} [Fintype I] [Ring K] {B : BasedRingData I K}

/-- Proposition 7.4, in the sense of Definition 7.3. Every categorification
by a unitary fusion category supplies the required rigid C*-tensor model. -/
theorem subfactorizable (Q : Categorification B ℂ C) :
    let := B.integralStar
    let := BasedRingData.complexStarModule (A := K)
    FusionBialgebra.Subfactorizable.{v,max 1 u} (B.fusionBialgebra Q.isUnital) := by
  let := B.integralStar
  let := BasedRingData.complexStarModule (A := K)
  let e := (Fintype.equivFin I).symm
  let R := e.trans Q.indices
  let := cstar C
  exact ⟨Mat_ (Pairs C),inferInstance,inferInstance,inferInstance,cstar C,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,scalarUnit C,
    diagonal R,algebra R,frobenius R,(coordinates R).relabel e,⟨grothendieckModel Q e⟩⟩

end CatLib.Categorification
