/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:06:48 +08:00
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

/-- Conjugation by diag(1,−1) on the integral modular group. -/
def modularReverse : SL(2,ℤ) →* SL(2,ℤ) where
  toFun g := ⟨!![g 0 0,-g 0 1; -g 1 0,g 1 1],by
    have h := g.property
    rw [Matrix.det_fin_two] at h ⊢
    simpa using h⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_mul' x y := by
    apply Subtype.ext
    change !![(x*y) 0 0,-(x*y) 0 1; -(x*y) 1 0,(x*y) 1 1] =
      !![x 0 0,-x 0 1; -x 1 0,x 1 1] * !![y 0 0,-y 0 1; -y 1 0,y 1 1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

@[simp] theorem modularReverse_S : modularReverse S = S⁻¹ := by decide
@[simp] theorem modularReverse_T : modularReverse T = T⁻¹ := by decide

/-- Reversing the orientation preserves every principal congruence subgroup. -/
theorem modularReverse_mem_Gamma {N : ℕ} {g : SL(2,ℤ)} (hg : g∈CongruenceSubgroup.Gamma N) :
    modularReverse g∈CongruenceSubgroup.Gamma N := by
  obtain ⟨a,b,c,d⟩ := CongruenceSubgroup.Gamma_mem.mp hg
  exact CongruenceSubgroup.Gamma_mem.mpr ⟨a,by simp [modularReverse,b],by simp [modularReverse,c],d⟩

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
