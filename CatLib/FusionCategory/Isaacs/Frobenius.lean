/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:31:09 +08:00
-/
module

public import CatLib.FusionCategory.Isaacs.Criterion

/-! # The Isaacs bound implies a Frobenius bound

Proposition 5.4 of Etingof, Nikshych and Ostrik. Column orthogonality
turns a sum of products of two Isaacs values into the square of the
required Frobenius quotient.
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


def conjugate (χ : K →+* ℂ) : K →+* ℂ := (starRingEnd ℂ).comp χ

omit [Fintype (SimpleClass C)] in
theorem conjugate_apply (χ : K →+* ℂ) (x : K) : conjugate χ x = star (χ x) := rfl

theorem classDim_conjugate (χ : K →+* ℂ) :
    classDim p hs (conjugate χ) = classDim p hs χ := by
  simp only [classDim_eq,mass,conjugate_apply,norm_star]

theorem scale_conjugate (s : ℚ) (χ : K →+* ℂ) :
    scale p hs s (conjugate χ) = scale p hs s χ := by rw [scale,scale,classDim_conjugate]

theorem scale_square (s : ℚ) (χ : K →+* ℂ) :
    scale p hs s χ ^ 2 * classDim p hs χ ^ ((2*s-1 : ℚ) : ℂ) =
      (globalDim p ^ (s : ℂ)) ^ 2 * classDim p hs χ := by
  rw [scale,mul_pow,mul_assoc,sq (classDim p hs χ ^ _),
    ← Complex.cpow_add _ _ (classDim_pos p hs χ).ne',
    ← Complex.cpow_add _ _ (classDim_pos p hs χ).ne']
  have e : 1 - (s : ℂ) + (1 - (s : ℂ)) + ((2*s-1 : ℚ) : ℂ) = 1 := by push_cast; ring
  rw [e,Complex.cpow_one]

theorem frobenius_square (s : ℚ) (χ : I → K →+* ℂ) (inj : Function.Injective χ) (i : I) :
    ∑ a, value p hs s (conjugate (χ a)) i.rep * value p hs s (χ a) i.rep *
        classDim p hs (χ a) ^ ((2*s-1 : ℚ) : ℂ) =
      (globalDim p ^ ((s+1/2 : ℚ) : ℂ) / pivotalDimension ℂ p i.rep) ^ 2 := by
  have h := column p hs χ inj i i
  simp only [ite_true] at h
  have e : (globalDim p ^ ((s+1/2 : ℚ) : ℂ)) ^ 2 =
      (globalDim p ^ (s : ℂ)) ^ 2 * globalDim p := by
    rw [sq,sq,← Complex.cpow_add _ _ (globalDim_pos p hs).ne',
      ← Complex.cpow_add _ _ (globalDim_pos p hs).ne',
      show ((s+1/2 : ℚ) : ℂ) + ((s+1/2 : ℚ) : ℂ) = (s : ℂ) + (s : ℂ) + 1 by push_cast; ring,
      Complex.cpow_add _ _ (globalDim_pos p hs).ne',Complex.cpow_one]
  rw [div_pow,e,← div_mul_eq_mul_div]
  suffices ∑ a, value p hs s (conjugate (χ a)) i.rep * value p hs s (χ a) i.rep *
      classDim p hs (χ a) ^ ((2*s-1 : ℚ) : ℂ) =
      (globalDim p ^ (s : ℂ)) ^ 2 / pivotalDimension ℂ p i.rep ^ 2 *
        ∑ a, classDim p hs (χ a) * star (χ a (of i.rep)) * χ a (of i.rep) by
    rwa [h] at this
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [value,value,conjugate_apply,scale_conjugate]
  calc
    _ = (scale p hs s (χ a) ^ 2 * classDim p hs (χ a) ^ ((2*s-1 : ℚ) : ℂ)) *
        star (χ a (of i.rep)) * χ a (of i.rep) / pivotalDimension ℂ p i.rep ^ 2 := by ring
    _ = _ := by rw [scale_square]; ring

variable {p hs} [IsMulCommutative (GrothendieckRing C)]

theorem IsIsaacsAt.frobenius {s : ℚ} (h : IsIsaacsAt p hs s) (le : 1/2 ≤ s) :
    IsFrobeniusAt p (s+1/2) := by
  obtain ⟨χ,inj⟩ := full_table p
  intro X _
  obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp (SimpleClass.of_rep (SimpleClass.of X))
  rw [← dim_iso p e]
  apply IsIntegral.of_pow (n := 2) (by decide)
  rw [← frobenius_square p hs s χ inj]
  exact IsIntegral.sum _ (fun a _ => ((h _ _).mul (h _ _)).mul
    (integral_rational_power (classDim_integral p hs (χ a)) (by linarith)))

theorem IsIsaacsAt.frobenius_one (h : IsIsaacsAt p hs (1/2)) : IsFrobeniusAt p 1 := by
  simpa only [show (1/2+1/2 : ℚ) = 1 by norm_num] using h.frobenius le_rfl

end CatLib.SphericalCharacter
