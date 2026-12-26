/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:06:48 +08:00
-/
/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted matrix conjugation lemmas from quantum-topology 4934c65.
-/
module

public import CatLib.Modular.CongruenceDescent
public import CatLib.Modular.GroupPresentation

/-! # Orientation reversal and equivariance on the two modular generators -/

@[expose] public section
namespace CatLib
open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup ModularGroup
set_option backward.isDefEq.respectTransparency false

/-- The square matrix obtained by changing the sign of the two off-diagonal entries. -/
def conjDiagMatrix (A : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![A 0 0, -A 0 1; -A 1 0, A 1 1]

/-- Changing the sign of the off-diagonal entries is compatible with the product of matrices. -/
theorem conjDiagMatrix_mul (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    conjDiagMatrix (A * B) = conjDiagMatrix A * conjDiagMatrix B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjDiagMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Changing the sign of the off-diagonal entries fixes the identity matrix. -/
theorem conjDiagMatrix_one : conjDiagMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conjDiagMatrix]

/-- Changing the sign of the off-diagonal entries does not change the determinant. -/
theorem det_conjDiagMatrix (A : Matrix (Fin 2) (Fin 2) ℤ) : (conjDiagMatrix A).det = A.det := by
  rw [conjDiagMatrix, Matrix.det_fin_two_of, Matrix.det_fin_two]
  ring

/-- Conjugation by diag(1,−1) on the integral modular group. -/
def modularReverse : SL(2,ℤ) →* SL(2,ℤ) where
  toFun g := ⟨conjDiagMatrix g, by rw [det_conjDiagMatrix, g.det_coe]⟩
  map_one' := Subtype.ext conjDiagMatrix_one
  map_mul' x y := Subtype.ext (conjDiagMatrix_mul x y)

@[simp] theorem modularReverse_S : modularReverse S = S⁻¹ := by decide
@[simp] theorem modularReverse_T : modularReverse T = T⁻¹ := by decide

/-- Reversing the orientation preserves every principal congruence subgroup. -/
theorem modularReverse_mem_Gamma {N : ℕ} {g : SL(2,ℤ)} (hg : g∈CongruenceSubgroup.Gamma N) :
    modularReverse g∈CongruenceSubgroup.Gamma N := by
  obtain ⟨a,b,c,d⟩ := CongruenceSubgroup.Gamma_mem.mp hg
  exact CongruenceSubgroup.Gamma_mem.mpr ⟨a,by simp [modularReverse,conjDiagMatrix,b],by simp [modularReverse,conjDiagMatrix,c],d⟩

/-- A pairing equivariant for inversion and translation intertwines the
full modular action, with the reversed orientation on the second variable. -/
theorem modularPair_equivariant_of_generators {α β : Type*}
    (q : α → α → β) (ρ : SL(2,ℤ) →* Equiv.Perm α) (R : SL(2,ℤ) →* Equiv.Perm β)
    (inv : ∀ x y, R S (q x y)=q (ρ S x) (ρ S⁻¹ y))
    (trans : ∀ x y, R T (q x y)=q (ρ T x) (ρ T⁻¹ y))
    (g : SL(2,ℤ)) (x y : α) :
    R g (q x y)=q (ρ g x) (ρ (modularReverse g) y) := by
  let K : Subgroup SL(2,ℤ) := {
    carrier := {h | ∀ a b, R h (q a b)=q (ρ h a) (ρ (modularReverse h) b)}
    one_mem' := by simp
    mul_mem' := by
      intro a b ha hb v w
      simp only [map_mul,Equiv.Perm.mul_apply]
      rw [hb,ha]
    inv_mem' := by
      intro a ha v w
      apply (R a).injective
      simp only [map_inv,Equiv.Perm.coe_inv,Equiv.apply_symm_apply]
      rw [ha]
      simp }
  have whole : (⊤ : Subgroup SL(2,ℤ)) ≤ K := by
    rw [← SpecialLinearGroup.SL2Z_generators,Subgroup.closure_le]
    rintro h (h|h)
    · subst h
      simpa [K] using inv
    · obtain rfl := Set.mem_singleton_iff.mp h
      simpa [K] using trans
  exact whole (Subgroup.mem_top g) x y

end CatLib
