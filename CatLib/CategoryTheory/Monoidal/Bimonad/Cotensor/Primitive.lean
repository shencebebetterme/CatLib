/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:12:39 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Pair
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-! # The primitive rank-two coalgebra over ℤ -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Primitive
open CategoryTheory MonoidalCategory Category Limits BraidedCategory
open ModuleCat.MonoidalCategory LaxCentralCoalgebra
open scoped ComonObj TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

abbrev K := ModuleCat.of ℤ (ℤ × ℤ)

def g : K := (1,0)
def x : K := (0,1)

def coact {A : ModuleCat ℤ} (D : A →ₗ[ℤ] A) : A ⟶ K ⊗ A :=
  ModuleCat.ofHom (TensorProduct.mk ℤ K A g + (TensorProduct.mk ℤ K A x).comp D)

theorem apply_coact {A : ModuleCat ℤ} (D : A →ₗ[ℤ] A) (v : A) :
    coact D v = g ⊗ₜ[ℤ] v + x ⊗ₜ[ℤ] D v := rfl

def differential : K →ₗ[ℤ] K :=
  (LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ)

def eps : K ⟶ 𝟙_ (ModuleCat ℤ) := ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)

@[simp] theorem eps_g : eps g = 1 := rfl
@[simp] theorem eps_x : eps x = 0 := rfl
@[simp] theorem diff_g : differential g = 0 := rfl
@[simp] theorem diff_x : differential x = g := rfl

theorem basis_ext {A : ModuleCat ℤ} {f h : K ⟶ A}
    (a : f g = h g) (b : f x = h x) : f = h := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  let m := v.1
  let n := v.2
  have w : v = m • g + n • x := by
    change (m,n) = m • ((1,0) : ℤ × ℤ) + n • ((0,1) : ℤ × ℤ)
    simp
  change f v = h v
  rw [w,map_add,map_add,map_zsmul,map_zsmul,map_zsmul,map_zsmul,a,b]

theorem dg : coact differential g = g ⊗ₜ[ℤ] g := by
  erw [apply_coact,diff_g,TensorProduct.tmul_zero,add_zero]

theorem dx : coact differential x = g ⊗ₜ[ℤ] x + x ⊗ₜ[ℤ] g := rfl

scoped instance : ComonObj K where
  counit := eps
  comul := coact differential
  counit_comul := by
    apply basis_ext
    · erw [ModuleCat.comp_apply,dg,whiskerRight_apply]
    · erw [ModuleCat.comp_apply,dx,map_add,whiskerRight_apply,whiskerRight_apply,
        eps_x,TensorProduct.zero_tmul,add_zero]
  comul_counit := by
    apply basis_ext
    · erw [ModuleCat.comp_apply,dg,whiskerLeft_apply]
    · erw [ModuleCat.comp_apply,dx,map_add,whiskerLeft_apply,whiskerLeft_apply,
        eps_x,TensorProduct.tmul_zero,zero_add]
  comul_assoc := by
    apply basis_ext
    · erw [ModuleCat.comp_apply,ModuleCat.comp_apply,ModuleCat.comp_apply,dg,
        whiskerLeft_apply,whiskerRight_apply,dg,associator_hom_apply]
    · erw [ModuleCat.comp_apply,ModuleCat.comp_apply,ModuleCat.comp_apply,dx,
        map_add,map_add,whiskerLeft_apply,whiskerLeft_apply,whiskerRight_apply,
        whiskerRight_apply,dg,dx,TensorProduct.tmul_add,TensorProduct.add_tmul,
        map_add,map_add,associator_hom_apply,associator_hom_apply,associator_hom_apply,add_assoc]

def structureMap : LaxCentralCoalgebra K where
  s A := (β_ K A).hom
  natural f := braiding_naturality_right K f
  unit := braiding_tensorUnit_right K
  tensor X Y := braiding_tensor_right_hom K X Y
  counit A := by rw [← braiding_naturality_left,braiding_tensorUnit_left]
  comul A := by rw [← braiding_naturality_left,braiding_tensor_left_hom]

instance (A : ModuleCat ℤ) : IsIso (structureMap.s A) :=
  inferInstanceAs (IsIso (β_ K A).hom)

theorem commutative : Δ[K] ≫ structureMap.s K = Δ[K] := by
  change coact differential ≫ (β_ K K).hom = coact differential
  apply basis_ext
  · erw [ModuleCat.comp_apply,dg,braiding_hom_apply]
  · erw [ModuleCat.comp_apply,dx,map_add,braiding_hom_apply,braiding_hom_apply,add_comm]

theorem cotensorable : structureMap.Cotensorable := by
  have : Module.Flat ℤ K := inferInstanceAs (Module.Flat ℤ (ℤ × ℤ))
  intro M N
  exact ⟨inferInstance,inferInstance⟩

end CatLib.Bimonad.Primitive
