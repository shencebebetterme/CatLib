/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:32:12 +08:00
-/
module

public import CatLib.FusionCategory.Isaacs.Frobenius

/-! # Normalizing the spherical character sums

Separate two distinguished arguments of `Iₙ` and `Jₙ,ₛ` from a finite
family of remaining arguments. This parametrizes all arities at least
two, including the case where the remaining product is empty.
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


variable {J : Type*}

def prepend (χ : K →+* ℂ) (η : J → K →+* ℂ) (j : Option J) : K →+* ℂ := j.elim χ η

variable [Fintype J]

theorem invariant_cons (χ : K →+* ℂ) (η : J → K →+* ℂ) :
    invariant p (prepend χ η) =
      ∑ i : I, pivotalDimension ℂ p i.rep * χ (of i.rep) *
        ∏ j, η j (of i.rep) / pivotalDimension ℂ p i.rep := by
  unfold invariant
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.prod_option]
  simp only [prepend,Option.elim]
  have d : pivotalDimension ℂ p i.rep ≠ 0 :=
    simple_quantumDimension_ne_zero ℂ (X := i.rep) (p.iso.app i.rep)
  field_simp

theorem invariant_cons_cons (χ ψ : K →+* ℂ) (η : J → K →+* ℂ) :
    invariant p (prepend χ (prepend ψ η)) =
      ∑ i : I, χ (of i.rep) * ψ (of i.rep) *
        ∏ j, η j (of i.rep) / pivotalDimension ℂ p i.rep := by
  rw [invariant_cons]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.prod_option]
  simp only [prepend,Option.elim]
  have d : pivotalDimension ℂ p i.rep ≠ 0 :=
    simple_quantumDimension_ne_zero ℂ (X := i.rep) (p.iso.app i.rep)
  field_simp

/-- The invariant `Jₙ,ₛ` with `n = |J| + 2`. -/
def joint (hs : p.IsSpherical) (s : ℚ) (χ ψ : K →+* ℂ) (η : J → K →+* ℂ) : ℂ :=
  globalDim p ^ ((Fintype.card J : ℂ) * (s : ℂ)) *
    (classDim p hs χ * classDim p hs ψ * ∏ j, classDim p hs (η j)) ^ (1 - (s : ℂ)) *
    invariant p (prepend χ (prepend ψ η))

omit [Fintype J] in
theorem classProduct_pos (η : J → K →+* ℂ) (t : Finset J) :
    0 < ∏ j ∈ t, classDim p hs (η j) := by
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one_pos
  | @insert j t hj ih =>
    rw [Finset.prod_insert hj]
    exact mul_pos (classDim_pos p hs _) ih

theorem product_scale (s : ℚ) (η : J → K →+* ℂ) :
    ∏ j, scale p hs s (η j) = globalDim p ^ ((Fintype.card J : ℂ) * (s : ℂ)) *
      (∏ j, classDim p hs (η j)) ^ (1 - (s : ℂ)) := by
  simp only [scale,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Complex.cpow_nat_mul]
  congr 1
  generalize (Finset.univ : Finset J) = t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    rw [Finset.prod_insert hj,Finset.prod_insert hj,
      positive_mul_cpow (classDim_pos p hs _) (classProduct_pos p hs η t),ih]

theorem joint_eq (s : ℚ) (χ ψ : K →+* ℂ) (η : J → K →+* ℂ) :
    joint p hs s χ ψ η =
      (classDim p hs χ * classDim p hs ψ) ^ (1 - (s : ℂ)) *
        (∏ j, scale p hs s (η j)) * invariant p (prepend χ (prepend ψ η)) := by
  rw [joint,product_scale,positive_mul_cpow
    (mul_pos (classDim_pos p hs χ) (classDim_pos p hs ψ)) (classProduct_pos p hs η _)]
  ring

theorem joint_quotient (s : ℚ) (χ ψ : K →+* ℂ) (η : J → K →+* ℂ) :
    joint p hs s χ ψ η / (classDim p hs χ * classDim p hs ψ) ^ (1 - (s : ℂ)) =
      ∑ i : I, χ (of i.rep) * ψ (of i.rep) * ∏ j, value p hs s (η j) i.rep := by
  have nz : (classDim p hs χ * classDim p hs ψ) ^ (1 - (s : ℂ)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (mul_ne_zero (classDim_pos p hs χ).ne' (classDim_pos p hs ψ).ne'))
  rw [joint_eq,mul_assoc,mul_div_cancel_left₀ _ nz,invariant_cons_cons,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [value,Finset.prod_div_distrib,Finset.prod_mul_distrib]
  ring

theorem joint_zero (χ ψ : K →+* ℂ) (η : J → K →+* ℂ) :
    joint p hs 0 χ ψ η =
      classDim p hs χ * classDim p hs ψ * (∏ j, classDim p hs (η j)) *
        invariant p (prepend χ (prepend ψ η)) := by
  simp only [joint,Rat.cast_zero,mul_zero,Complex.cpow_zero,sub_zero,Complex.cpow_one,one_mul]

end CatLib.SphericalCharacter
