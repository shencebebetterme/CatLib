/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:55:18 +08:00
-/
module

public import CatLib.FusionCategory.LongoRehren.Dimension
public import CatLib.FusionCategory.LongoRehren.TraceChannels

/-! # The scale in Liu–Palcoux–Wu, Proposition 7.4

The display on p. 25 multiplies multiplication by the fourth root of
the global dimension and says that the same multiple of the unit is
the canonical inclusion. With the raw Fourier map and functionals,
canonicity then requires global dimension one. The canonically
normalized pair has the desired convolution in all dimensions.
-/

@[expose] public section
noncomputable section
namespace CatLib.LongoRehren
open CategoryTheory Category MonoidalCategory Limits
open CStarCategory UnitaryMonoidalCategory MonObj QuantumSchur Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]

attribute [local instance] cstar
variable {I : Type} [Fintype I] (R : I ≃ SimpleClass C)
local notation "A" => diagonal R

attribute [local instance] algebra
local notation "D" => fusionGlobalFPDim (C := C) ℂ
local notation "S" i => SimpleClass.rep (R i)

def fourth (C : Type*) [Category* C] [UnitaryFusionCategory C] : ℂ :=
  ↑(Real.sqrt (Real.sqrt (fusionGlobalFPDim (C := C) ℂ)))

theorem fourth_ne (C : Type*) [Category* C] [UnitaryFusionCategory C] :
    fourth C ≠ 0 :=
  Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (dimension_pos C))).ne'

theorem fourth_mul (C : Type*) [Category* C] [UnitaryFusionCategory C] :
    star (fourth C) * fourth C = (↑(Real.sqrt (fusionGlobalFPDim (C := C) ℂ)) : ℂ) := by
  simp only [fourth,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
    Real.mul_self_sqrt (Real.sqrt_nonneg _)]

@[instance_reducible] def printedAlgebra : MonObj (diagonal R) :=
  rescale A (fourth C) (fourth_ne C)

theorem printed_frobenius :
    letI := printedAlgebra R
    IsBimoduleComultiplication (dagger μ[A]) :=
  rescale_frobenius (fourth C) (fourth_ne C) (frobenius R)

theorem printed_unit :
    letI := printedAlgebra R
    fourth C • η[A] = dagger (counit R) :=
  smul_inv_smul₀ (fourth_ne C) _

theorem printed_mul (i j k : I) :
    letI := printedAlgebra R
    μ[A] (i,j) k = fourth C • ((rootDim (S i) * rootDim (S j) * rootDim (S k)) •
      ∑ a, paired (projection (S k) ((S i) ⊗ (S j)) a)) :=
  congrArg (fourth C • ·) (multiplication_onb (S k) (S i) (S j))

theorem printed_iff :
    (letI := printedAlgebra R
     IsCanonical (scalarUnit C) (printed_frobenius R)) ↔ D = 1 := by
  refine (rescale_canonical_iff (fourth C) (fourth_ne C) (scalarUnit C) (coordinates R)
    (frobenius R) (isometric R)).trans ?_
  rw [fourth_mul,Complex.ofReal_eq_one]
  constructor
  · intro h
    rw [← Real.sq_sqrt (dimension_pos C).le,h,one_pow]
  exact fun h => by rw [h,Real.sqrt_one]

theorem printed_not_canonical [Nontrivial I] :
    letI := printedAlgebra R
    ¬ IsCanonical (scalarUnit C) (printed_frobenius R) := by
  intro h
  have t := (fusionGlobalFPDim_eq_one_iff_unitClass ℂ).mp ((printed_iff R).mp h)
  obtain ⟨i,j,n⟩ := exists_pair_ne I
  exact n (R.injective ((t _).trans (t _).symm))

theorem printed_unit_ne :
    letI := printedAlgebra R
    η[A] ≠ 0 := rescale_nonzero (fourth C) (fourth_ne C) (unit_ne R)

theorem printed_normalized {J : Type*} [Fintype J] (e : I ≃ J) (x y : J → ℂ) :
    (letI := printedAlgebra R
     ((Coordinates.relabel (coordinates R) e).pair (scalarUnit C) (printed_frobenius R)
       (printed_unit_ne R)).canonical.convolution x y) =
      let E := (coordinates R).relabel e
      E.eval.symm (convolution (E.eval x) (E.eval y)) :=
  rescale_canonical (fourth C) (fourth_ne C) (scalarUnit C) ((coordinates R).relabel e)
    (frobenius R) (unit_ne R) (isometric R) x y

end CatLib.LongoRehren

namespace CatLib.LongoRehren
open CategoryTheory QuantumSchur FusionBialgebra
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]
    {I K : Type*} [Fintype I] [Ring K] {B : BasedRingData I K}
    (Q : Categorification B ℂ C) {J : Type} [Fintype J] (e : J ≃ I)
attribute [local instance] cstar
local notation "R" => e.trans Q.indices

/-- For the multiplication and unit displayed on p. 25 the comparison
holds after canonical normalization of the Fourier pair. -/
theorem normalized_equivalence :
    let := B.integralStar
    let := BasedRingData.complexStarModule (A := K)
    letI := printedAlgebra R
    let P := B.fusionBialgebra Q.isUnital
    let T := (((coordinates R).relabel e).pair (scalarUnit C) (printed_frobenius R)
      (printed_unit_ne R)).canonical
    ∃ a : (ℂ ⊗[ℤ] K) ≃⋆ₐ[ℂ] Dual (printed_frobenius R),
      (∀ x, a (P.fourier x) = T.fourier x) ∧
      (∀ x, T.trace (a x) = P.trace x) ∧ P.integral = T.integral := by
  let := B.integralStar
  let := BasedRingData.complexStarModule (A := K)
  let := printedAlgebra R
  let P := B.fusionBialgebra Q.isUnital
  let T := (((coordinates R).relabel e).pair (scalarUnit C) (printed_frobenius R)
    (printed_unit_ne R)).canonical
  have c : P.convolution = T.convolution := by
    funext x y
    exact (schur_eq Q e x y).trans (printed_normalized R e x y).symm
  exact ⟨convolutionEquiv c,convolutionEquiv_fourier c,convolutionEquiv_trace c,
    integral_eq_of_convolution c⟩

end CatLib.LongoRehren
