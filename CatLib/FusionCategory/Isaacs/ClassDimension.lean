/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:28:17 +08:00
-/
module

public import CatLib.FusionCategory.Center.SphericalCharacter
public import CatLib.FusionRing.CharacterColumns
public import CatLib.FusionRing.Analysis.Spectrum

/-! # Class dimensions and spherical column orthogonality

The weights in §5 of Etingof, Nikshych and Ostrik are dimensions of
specific central objects. First identify them with the global dimension
divided by the squared length of a character row, allowing non-real
character values. Then obtain column orthogonality for a commutative ring.
-/

@[expose] public section
noncomputable section
namespace CatLib.SphericalCharacter
open CategoryTheory MonoidalCategory FusionCenter InducedUnit GrothendieckRing
open scoped Classical ComplexOrder
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 125000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "K" => GrothendieckRing C
local notation "I" => SimpleClass C


def globalDim : ℂ := ∑ i : I, pivotalDimension ℂ p i.rep ^ 2

def classDim (hs : p.IsSpherical) (χ : K →+* ℂ) : ℂ :=
  pivotalDimension ℂ p (centralObject p hs χ).1

def mass (χ : K →+* ℂ) : ℂ := ∑ i : I, (‖χ (of i.rep)‖ ^ 2 : ℝ)

theorem classDim_pos (χ : K →+* ℂ) : 0 < classDim p hs χ := by
  let := central_nontrivial p hs χ
  let : Simple (centralObject p hs χ) := SimpleClass.simple_rep _
  exact central_dimension_positive p hs _

theorem classDim_integral (χ : K →+* ℂ) : IsIntegral ℤ (classDim p hs χ) :=
  pivotalDimension_isIntegral ℂ p _

theorem globalDim_integral : IsIntegral ℤ (globalDim p) :=
  IsIntegral.sum _ (fun i _ => (pivotalDimension_isIntegral ℂ p i.rep).pow 2)

include hs in
theorem globalDim_pos : 0 < globalDim p := sphericalGlobalDimension_positive p hs

omit [Fintype (SimpleClass C)] in
theorem unit_basis : (multifusionBasis ℂ C).IsUnital :=
  ⟨fusionUnitClass ℂ, by rw [multifusionBasis_apply,of_iso (fusionUnitClassRepIso ℂ),of_unit]⟩

theorem character_dual (χ : K →+* ℂ) (i : I) :
    χ (of (fusionDualClass ℂ i).rep) = star (χ (of i.rep)) := by
  simpa only [multifusionBasis_apply,multifusionBasis_dual] using
    (multifusionBasis ℂ C).character_star unit_basis χ i

theorem mass_eq_sum (χ : K →+* ℂ) : mass χ =
    ∑ i : I, χ (of i.rep) * χ (of (fusionDualClass ℂ i).rep) := by
  simp only [mass,character_dual,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem mass_integral (χ : K →+* ℂ) : IsIntegral ℤ (mass χ) := by
  rw [mass_eq_sum]
  exact IsIntegral.sum _ (fun _ _ =>
    (grothendieck_character_isIntegral χ _).mul (grothendieck_character_isIntegral χ _))

theorem mass_eq (χ : K →+* ℂ) : mass χ = globalDim p / classDim p hs χ := by
  let := central_nontrivial p hs χ
  let : Simple (centralObject p hs χ) := SimpleClass.simple_rep _
  obtain ⟨u,f,h⟩ := normalized p hs χ
  have e := coefficient_orthogonality p hs (centralObject p hs χ) u u f f
  simp only [coefficient_eq p hs χ h,h,mul_one] at e
  exact (mass_eq_sum χ).trans e

theorem classDim_eq (χ : K →+* ℂ) : classDim p hs χ = globalDim p / mass χ := by
  rw [mass_eq p hs,div_div_eq_mul_div,mul_div_cancel_left₀ _ (globalDim_pos p hs).ne']

theorem mass_ne_zero (χ : K →+* ℂ) : mass χ ≠ 0 := by
  have h := (multifusionBasis ℂ C).rowMass_pos unit_basis χ
  simpa only [BasedRingData.rowMass,multifusionBasis_apply,Complex.ofReal_sum,mass]
    using Complex.ofReal_ne_zero.mpr h.ne'

open CharacterProjector in
theorem pivotal_classDim {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (q : PivotalStructure C) (h : q.IsSpherical) :
    classDim q h (pivotalCharacter q) = 1 := by
  have e : mass (pivotalCharacter q) = globalDim q := by
    simp only [mass_eq_sum,character_dual,pivotalCharacter_of,Complex.star_def,
      sphericalDimension_real q h,globalDim,sq]
  rw [classDim_eq,e,div_self (globalDim_pos q h).ne']

variable [IsMulCommutative (GrothendieckRing C)]

include p in
theorem full_table : ∃ χ : I → K →+* ℂ, Function.Injective χ := by
  let := SimpleClass.fintype ℂ (Center C)
  have coeff (X : C) : (simpleBasis ℂ).equivFun (of X) =
      fun i : I => (Module.finrank ℂ (i.rep ⟶ X) : ℤ) := by
    apply (simpleBasis ℂ).equivFun.symm.injective
    rw [LinearEquiv.symm_apply_apply,Module.Basis.equivFun_symm_apply]
    simp only [simpleBasis_apply]
    exact of_eq_sum_simples ℂ X
  have comm (i j l : I) : fusionMultiplicity ℂ i.rep j.rep l.rep =
      fusionMultiplicity ℂ j.rep i.rep l.rep := by
    have h : of (i.rep ⊗ j.rep) = of (j.rep ⊗ i.rep) := by rw [of_tensor,of_tensor,mul_comm']
    have e := congrArg (simpleBasis ℂ).equivFun h
    rw [coeff,coeff] at e
    exact Int.ofNat_injective (congrFun e l)
  obtain ⟨χ,diff⟩ := exists_full_character_family p comm
  refine ⟨χ,fun i j e => ?_⟩
  by_contra h
  obtain ⟨k,hk⟩ := diff i j h
  exact hk (DFunLike.congr_fun e _)

omit [IsMulCommutative (GrothendieckRing C)] in
theorem column (χ : I → K →+* ℂ) (inj : Function.Injective χ) (i j : I) :
    ∑ a, classDim p hs (χ a) * star (χ a (of i.rep)) * χ a (of j.rep) =
      if i = j then globalDim p else 0 := by
  obtain ⟨u,hu⟩ := unit_basis (C := C)
  have h := (multifusionBasis ℂ C).character_column_orthogonality χ inj
    (fun a => (multifusionBasis ℂ C).character_star unit_basis (χ a)) u hu i j
  simp only [multifusionBasis_apply,Complex.ofReal_sum] at h
  rw [← mul_one (globalDim p),← mul_zero (globalDim p),← mul_ite,← h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [classDim_eq,mass]
  ring

end CatLib.SphericalCharacter
