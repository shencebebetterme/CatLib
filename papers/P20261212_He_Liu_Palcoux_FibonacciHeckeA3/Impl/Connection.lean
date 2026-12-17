/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.ExceptionalAlgebras

/-! # Left path bases and remote trivalent coefficients

The first path passes through the unit. The paths through the marked
simple are ordered first by the inner trivalent vertex, then by the
outer one. On the right we give each transported row separately.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] {m n : ℕ} [NeZero n]
    {slot : Fin m → Fin m → Fin n} {U : C}

structure PathFrame (U : C) (slot : Fin m → Fin m → Fin n) where
  cap : ℂ ≃ₗ[ℂ] (U ⊗ U ⟶ 𝟙_ C)
  v : Module.Basis (Fin m) ℂ (U ⊗ U ⟶ U)
  w : Module.Basis (Fin m) ℂ ((U ⊗ U) ⊗ U ⟶ 𝟙_ C)
  z : Module.Basis (Fin n) ℂ ((U ⊗ U) ⊗ U ⟶ U)
  unit : ∀ i, v i ▷ U ≫ cap 1 = w i
  first : cap 1 ▷ U ≫ (λ_ U).hom = z 0
  tree : ∀ i k, v i ▷ U ≫ v k = z (slot i k)

namespace PathFrame
variable (p : PathFrame U slot)

abbrev tri := p.v.equivFun.symm
abbrev out := p.z.equivFun
abbrev toUnit := p.w.equivFun

theorem unit_row (t : Fin m → ℂ) : p.toUnit (p.tri t ▷ U ≫ p.cap 1) = t := by
  rw [tri, Module.Basis.equivFun_symm_apply]
  simp only [sum_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp,
    Linear.smul_comp, p.unit]
  rw [← Module.Basis.equivFun_symm_apply, toUnit, LinearEquiv.apply_symm_apply]

theorem cap_row (j : Fin n) :
    p.out (p.cap 1 ▷ U ≫ (λ_ U).hom) j = if j.val = 0 then 1 else 0 := by
  rw [p.first, out, Module.Basis.equivFun_self]
  apply if_congr _ rfl rfl
  rw [Fin.ext_iff, Fin.val_zero]
  exact eq_comm

theorem tree_row (i k : Fin m) (j : Fin n) :
    p.out (p.v i ▷ U ≫ p.v k) j = if slot i k = j then 1 else 0 := by
  rw [p.tree, out, Module.Basis.equivFun_self]

theorem left (t s : Fin m → ℂ) (j : Fin n) :
    p.out (p.tri t ▷ U ≫ p.tri s) j =
      ∑ i, ∑ k, if slot i k = j then t i * s k else 0 := by
  simp only [tri, Module.Basis.equivFun_symm_apply, sum_whiskerRight,
    MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp, Linear.smul_comp,
    Preadditive.comp_sum, Linear.comp_smul, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, p.tree_row, mul_ite, mul_one, mul_zero,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- The matrix of the inner vertex in the basis on the remote edge. -/
def Remote (g : U ⊗ U ⟶ U) (T : Fin n → Fin m → ℂ) : Prop :=
  ∀ i, (α_ U U U).hom ≫ U ◁ g ≫ p.v i = p.out.symm fun j => T j i

theorem remote_entry {g : U ⊗ U ⟶ U} {T : Fin n → Fin m → ℂ}
    (h : p.Remote g T) (i : Fin m) (j : Fin n) :
    p.out ((α_ U U U).hom ≫ U ◁ g ≫ p.v i) j = T j i := by
  rw [h, LinearEquiv.apply_symm_apply]

theorem right {g : U ⊗ U ⟶ U} {T : Fin n → Fin m → ℂ}
    (h : p.Remote g T) (t : Fin m → ℂ) (j : Fin n) :
    p.out ((α_ U U U).hom ≫ U ◁ g ≫ p.tri t) j = ∑ i, t i * T j i := by
  simp only [tri, Module.Basis.equivFun_symm_apply, Preadditive.comp_sum, Linear.comp_smul,
    map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, p.remote_entry h]

end PathFrame
end CatLib.MoritaClassification
