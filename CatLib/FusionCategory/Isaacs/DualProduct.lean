/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:45:10 +08:00
-/
module

public import CatLib.FusionCategory.Isaacs.JointMoment

/-! # The Frobenius algebra of normalized characters

Remark 4.6 of Etingof, Nikshych and Ostrik, in the setting of a full
table of one-dimensional characters. The underlying algebra is the
pointwise algebra on the simple classes. The dimension character is
its unit, and multiplication in the normalized row basis has the
stated cubic structure constants.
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

open CharacterProjector

def row (χ : K →+* ℂ) : I → ℂ :=
  fun i => χ (of i.rep) / pivotalDimension ℂ p i.rep

omit [Fintype (SimpleClass C)] in
theorem dim_ne (i : I) : pivotalDimension ℂ p i.rep ≠ 0 :=
  simple_quantumDimension_ne_zero ℂ (X := i.rep) (p.iso.app i.rep)

theorem row_pivotal : row p (pivotalCharacter p) = 1 := by
  funext i
  rw [row,pivotalCharacter_of,div_self (dim_ne p i)]
  rfl

def rowTrace : (I → ℂ) →ₗ[ℂ] ℂ where
  toFun x := ∑ i : I, pivotalDimension ℂ p i.rep ^ 2 * x i
  map_add' := by intros; simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intros
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

def rowForm : LinearMap.BilinForm ℂ (I → ℂ) :=
  LinearMap.mk₂ ℂ (fun x y => rowTrace p (x*y))
    (by intros; rw [add_mul,map_add]) (by intros; rw [smul_mul_assoc,map_smul])
    (by intros; rw [mul_add,map_add]) (by intros; rw [mul_smul_comm,map_smul])

theorem rowForm_apply (x y : I → ℂ) : rowForm p x y = rowTrace p (x*y) := rfl

theorem rowForm_invariant (x y z : I → ℂ) :
    rowForm p (x*y) z = rowForm p x (y*z) := by rw [rowForm_apply,rowForm_apply,mul_assoc]

theorem rowForm_nondegenerate : (rowForm p).Nondegenerate := by
  apply LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr
  rw [LinearMap.ker_eq_bot']
  intro x h
  funext i
  have t := LinearMap.congr_fun h (Pi.single i 1)
  rw [rowForm_apply] at t
  simp only [rowTrace,LinearMap.coe_mk,AddHom.coe_mk,Pi.mul_apply,Pi.single_apply,mul_ite,
    mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true,LinearMap.zero_apply] at t
  exact (mul_eq_zero.mp t).resolve_left (pow_ne_zero _ (dim_ne p i))

theorem trace_product {J : Type*} [Fintype J] (η : J → K →+* ℂ) :
    rowTrace p (∏ j, row p (η j)) = invariant p η := by
  simp only [rowTrace,LinearMap.coe_mk,AddHom.coe_mk,Finset.prod_apply,row,invariant]

theorem row_orthogonal (χ ψ : K →+* ℂ) :
    rowForm p (row p χ) (row p (conjugate ψ)) = if χ = ψ then mass χ else 0 := by
  have h : rowForm p (row p χ) (row p (conjugate ψ)) =
      ∑ i : I, χ (of i.rep) * ψ (of (fusionDualClass ℂ i).rep) := by
    rw [rowForm_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.mul_apply,row,conjugate_apply,character_dual]
    have := dim_ne p i
    field_simp
  rw [h]
  split
  next e => subst ψ; exact (mass_eq_sum χ).symm
  next ne =>
    simpa only [multifusionBasis_apply,multifusionBasis_dual] using
      (multifusionBasis ℂ C).character_orthogonality χ ψ ne

variable (χ : SimpleClass C → GrothendieckRing C →+* ℂ) (inj : Function.Injective χ)

def rowCoordinates : (I → ℂ) →ₗ[ℂ] (I → ℂ) :=
  LinearMap.pi (fun j => (mass (χ j))⁻¹ • (rowForm p).flip (row p (conjugate (χ j))))

theorem rowCoordinates_apply (x : I → ℂ) (j : I) :
    rowCoordinates p χ x j = (mass (χ j))⁻¹ * rowForm p x (row p (conjugate (χ j))) := rfl

include inj

theorem rowCoordinates_row (i : I) : rowCoordinates p χ (row p (χ i)) = Pi.single i 1 := by
  funext j
  rw [rowCoordinates_apply,row_orthogonal,Pi.single_apply,inj.eq_iff]
  by_cases h : i = j
  · subst j
    simp only [ite_true,inv_mul_cancel₀ (mass_ne_zero _)]
  · simp [h,Ne.symm h]

theorem rowCoordinates_bijective : Function.Bijective (rowCoordinates p χ) := by
  have s : Function.Surjective (rowCoordinates p χ) := by
    intro x
    refine ⟨∑ i, x i • row p (χ i),?_⟩
    rw [map_sum]
    funext j
    simp only [Finset.sum_apply,map_smul,rowCoordinates_row p χ inj,Pi.smul_apply,smul_eq_mul,
      Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  exact ⟨LinearMap.injective_iff_surjective.mpr s,s⟩

def rowBasis (inj : Function.Injective χ) : Module.Basis I ℂ (I → ℂ) :=
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective _ (rowCoordinates_bijective p χ inj))

theorem rowBasis_apply (i : I) : rowBasis p χ inj i = row p (χ i) := by
  rw [rowBasis,Module.Basis.coe_ofEquivFun]
  exact (LinearEquiv.symm_apply_eq _).mpr (rowCoordinates_row p χ inj i).symm

def cubic (α β γ : K →+* ℂ) : ℂ :=
  invariant p (prepend α (prepend β (fun _ : Unit => γ)))

omit inj [Fintype (SimpleClass C)] in
theorem product_prepend {J : Type*} [Fintype J] (α : K →+* ℂ) (η : J → K →+* ℂ) :
    (∏ j, row p (prepend α η j)) = row p α * ∏ j, row p (η j) := by
  rw [Fintype.prod_option]
  rfl

/-- The normalized cubic constants in the pointwise algebra. -/
theorem row_product (α β : K →+* ℂ) :
    row p α * row p β = ∑ a, ((mass (χ a))⁻¹ * cubic p α β (conjugate (χ a))) • row p (χ a) := by
  refine ((rowBasis p χ inj).sum_repr _).symm.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [rowBasis_apply,rowBasis,Module.Basis.ofEquivFun_repr_apply]
  change ((mass (χ i))⁻¹ * rowForm p (row p α * row p β) _) • _ = _
  rw [rowForm_apply,cubic,← trace_product,product_prepend,product_prepend,mul_assoc]
  simp

/-- The recursion with two distinguished characters and arbitrary
remaining arguments. -/
theorem invariant_recursion {J : Type*} [Fintype J] (α β : K →+* ℂ) (η : J → K →+* ℂ) :
    invariant p (prepend α (prepend β η)) =
      ∑ a, (mass (χ a))⁻¹ * invariant p (prepend (χ a) η) *
        cubic p α β (conjugate (χ a)) := by
  rw [← trace_product,product_prepend,product_prepend,← mul_assoc,row_product p χ inj,
    Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_mul_assoc,map_smul,smul_eq_mul,← trace_product,product_prepend]
  ring

section
variable [IsMulCommutative (GrothendieckRing C)]

/-- A full table, used only to reindex sums by the characters themselves. -/
def characterEquiv (p : PivotalStructure C) : I ≃ (K →+* ℂ) :=
  Equiv.ofBijective (full_table p).choose ⟨(full_table p).choose_spec,
    characters_exhaustive (simpleBasis ℂ) _ (full_table p).choose_spec rfl⟩

@[instance_reducible] def characterFintype (p : PivotalStructure C) : Fintype (K →+* ℂ) :=
  Fintype.ofEquiv _ (characterEquiv p)

omit inj in
theorem character_product (α β : K →+* ℂ) :
    letI := characterFintype p
    row p α * row p β = ∑ ρ : K →+* ℂ, ((mass ρ)⁻¹ * cubic p α β (conjugate ρ)) • row p ρ := by
  let := characterFintype p
  rw [← Equiv.sum_comp (characterEquiv p)]
  exact row_product p _ (characterEquiv p).injective _ _

omit inj in
theorem character_recursion {J : Type*} [Fintype J] (α β : K →+* ℂ) (η : J → K →+* ℂ) :
    letI := characterFintype p
    invariant p (prepend α (prepend β η)) =
      ∑ ρ : K →+* ℂ, (mass ρ)⁻¹ * invariant p (prepend ρ η) * cubic p α β (conjugate ρ) := by
  let := characterFintype p
  rw [← Equiv.sum_comp (characterEquiv p)]
  exact invariant_recursion p _ (characterEquiv p).injective _ _ _

end
end CatLib.SphericalCharacter
