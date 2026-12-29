/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:51:30 +08:00
-/
module

public import CatLib.NumberTheory.CyclicCubicEmbeddings
public import CatLib.NumberTheory.QuadraticCyclotomicCharacter

/-! # The faithful Fourier mode of a cyclic cubic field

The squared norm of the nontrivial Fourier coefficient is the
squared projected length. Its real part distinguishes the first
embedding from the other two.
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclicCubic
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem cube_root {z : ℂ} (cube : z^3 = 1) (ne : z ≠ 1) :
    z*conj z = 1 ∧ z^2 = conj z ∧ z + conj z = -1 := by
  have h : z * conj z = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.norm_eq_one_of_pow_eq_one cube (by decide)]
    norm_num
  have q : z^2 = conj z := by
    apply mul_left_cancel₀ (show z ≠ 0 from fun hz => by rw [hz,zero_mul] at h; exact zero_ne_one h)
    rw [h]
    rw [← pow_succ']
    exact cube
  refine ⟨h,q,?_⟩
  rw [← q]
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr ne)
  linear_combination cube

theorem affine_norm {z : ℂ} (cube : z^3 = 1) (ne : z ≠ 1) (a b : ℝ) :
    ‖(a:ℂ) + z*b‖^2 = a^2 - a*b + b^2 := by
  obtain ⟨h,_,v⟩ := cube_root cube ne
  apply Complex.ofReal_injective
  rw [Complex.sq_norm,← Complex.mul_conj]
  simp only [map_add,map_mul,Complex.conj_ofReal,Complex.ofReal_add,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow]
  linear_combination (b:ℂ)^2 * h + ((a:ℂ)*b)*v

namespace Frame

variable {K : IntermediateField ℚ ℂ} (F : Frame K)
local notation "Γ" => (K ≃ₐ[ℚ] K)
local notation "ω" => ZMod.stdAddChar (1 : ZMod 3)

def scalar : Γ →* ℂ where
  toFun g := ω ^ (F.e.symm g).val
  map_one' := by rw [← F.e_zero,F.e.symm_apply_apply]; simp
  map_mul' := by
    intro a b
    obtain ⟨i,rfl⟩ := F.e.surjective a
    obtain ⟨j,rfl⟩ := F.e.surjective b
    rw [← F.e_add,F.e.symm_apply_apply,F.e.symm_apply_apply,F.e.symm_apply_apply,
      Fin.val_add,← pow_eq_pow_mod _ (stdAddChar_one_primitive 3).pow_eq_one,pow_add]

def character : Γ →* ℂˣ := F.scalar.toHomUnits

theorem character_e (i : Fin 3) : (F.character (F.e i) : ℂ) = ω ^ i.val := by
  rw [character,MonoidHom.coe_toHomUnits]
  change ω ^ (F.e.symm (F.e i)).val = _
  rw [F.e.symm_apply_apply]

theorem character_injective : Function.Injective F.character := by
  intro a b h
  obtain ⟨i,rfl⟩ := F.e.surjective a
  obtain ⟨j,rfl⟩ := F.e.surjective b
  have u := congrArg Units.val h
  rw [F.character_e,F.character_e] at u
  exact congrArg F.e (Fin.ext ((stdAddChar_one_primitive 3).pow_inj i.isLt j.isLt u))

variable [Fintype (K ≃ₐ[ℚ] K)]

def coefficient (x : K) : ℂ := ∑ g : Γ, (F.character g : ℂ) * (g x : ℂ)

theorem sum_re (x : K) : (∑ g : Γ, (g x : ℂ).re) = tr (F.vector x) := by
  rw [← Equiv.sum_comp F.e,Fin.sum_univ_three]
  simp only [tr,vector,← F.lift]

theorem coefficient_eq (x : K) :
    F.coefficient x = ((F.vector x 0 - F.vector x 2 : ℝ) : ℂ) +
      ω * ((F.vector x 1 - F.vector x 2 : ℝ) : ℂ) := by
  have u (i : Fin 3) : (F.e i x : ℂ) = (F.vector x i : ℂ) :=
    (F.lift i x).symm.trans (F.ofReal x.property i).symm
  obtain ⟨_,q,p⟩ := cube_root (stdAddChar_one_primitive 3).pow_eq_one
    ((stdAddChar_one_primitive 3).ne_one (by decide))
  rw [coefficient,← Equiv.sum_comp F.e,Fin.sum_univ_three]
  simp only [character_e,u,Fin.val_zero,Fin.val_one,show (2:Fin 3).val = 2 from rfl,
    pow_zero,one_mul,pow_one,q,Complex.ofReal_sub]
  linear_combination (F.vector x 2 : ℂ) * p

theorem coefficient_norm (x : K) : ‖F.coefficient x‖^2 = spread (F.vector x) := by
  rw [F.coefficient_eq,affine_norm (stdAddChar_one_primitive 3).pow_eq_one
    ((stdAddChar_one_primitive 3).ne_one (by decide))]
  unfold spread middle tr
  ring

theorem coefficient_re (x : K) :
    2 * (F.coefficient x).re = 3 * (x : ℂ).re - tr (F.vector x) := by
  have w := (cube_root (stdAddChar_one_primitive 3).pow_eq_one
    ((stdAddChar_one_primitive 3).ne_one (by decide))).2.2
  have h : 2 * (ω).re = -1 := by
    rw [Complex.add_conj] at w
    exact_mod_cast w
  rw [F.coefficient_eq,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,tr,F.vector_zero]
  linear_combination (F.vector x 1 - F.vector x 2) * h

end Frame
end CatLib.CyclicCubic
