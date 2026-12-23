/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 10:46:24 +08:00
-/
module

public import CatLib.FusionCategory.Characters.Conjugacy.Evaluation

/-! # The symmetric Frobenius trace on the Grothendieck algebra -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.CharacterTable
open CategoryTheory MonoidalCategory Limits Category
open scoped Classical TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option quotPrecheck false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
    [FusionCategory k C] {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
    (p : PivotalStructure C)
local notation "R" => k ⊗[ℤ] GrothendieckRing C
local notation "B" => (GrothendieckRing.compositionBasis (C := C) k).baseChange k
local notation "U" => I.obj (𝟙_ C)
variable [Fintype (SimpleClass C)]
local notation "A" => Sigma.fst (U)
local notation "D" => fusionDualClass (C := C) k
local notation "G" => categoricalDimOfIso k (fun i : SimpleClass C => p.iso.app i.rep)
local notation "o" => fusionUnitClass (C := C) k

def tau : (R) →ₗ[k] k := (B).coord (o)

theorem tau_object (X : C) :
    tau k (1 ⊗ₜ[ℤ] GrothendieckRing.of X) = (Module.finrank k (𝟙_ C ⟶ X) : k) := by
  have t : (1 ⊗ₜ[ℤ] GrothendieckRing.of X : R) =
      ∑ i : SimpleClass C, (Module.finrank k (i.rep ⟶ X) : k) • (B) i := by
    rw [GrothendieckRing.of_eq_sum_simples k X,TensorProduct.tmul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [TensorProduct.tmul_smul,Module.Basis.baseChange_apply,
      GrothendieckRing.compositionBasis_apply]
    simp only [Nat.cast_smul_eq_nsmul]
  rw [t]
  simp only [map_sum,map_smul,tau,Module.Basis.coord_apply,Module.Basis.repr_self,
    Finsupp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  exact congrArg Nat.cast (Linear.homCongr k (fusionUnitClassRepIso k) (Iso.refl X)).finrank_eq

theorem symmetric (x y : R) : tau k (x*y) = tau k (y*x) := by
  rw [← (B).sum_repr x,← (B).sum_repr y,Finset.sum_mul,Finset.mul_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.sum_mul,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mul_assoc,mul_smul_comm,mul_smul_comm,smul_mul_assoc,map_smul,map_smul,
    map_smul,map_smul]
  congr 2
  change (B).repr _ (o) = (B).repr _ (o)
  rw [unit_product,unit_product]
  congr 1
  exact propext ⟨fun e => by rw [← e,dual_dual],fun e => by rw [← e,dual_dual]⟩

/-- Equations (6.4)–(6.5). The basis dual to the simple basis is its duality permutation. -/
def theta : Module.Dual k (R) ≃ₗ[k] (R) where
  toFun f := ∑ i : SimpleClass C, f ((B) ((D) i)) • (B) i
  invFun x := (tau k).comp (LinearMap.mulRight k x)
  left_inv f := by
    apply (B).ext
    intro i
    change (B).repr ((B) i * _) (o) = _
    rw [vacuum]
    simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,
      Module.Basis.repr_self,Finsupp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,dual_dual]
  right_inv x := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((B).sum_repr x)
    change (B).repr ((B) ((D) i) * x) (o) • _ = _
    rw [vacuum,dual_dual]
  map_add' f g := by simp only [LinearMap.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c f := by simp only [LinearMap.smul_apply,RingHom.id_apply,Finset.smul_sum,smul_eq_mul,smul_smul]

theorem tau_theta (f : Module.Dual k (R)) (x : R) : tau k (x * theta k f) = f x := by
  change (theta k).symm (theta k f) x = f x
  rw [LinearEquiv.symm_apply_apply]

variable (α : (k ⊗[ℤ] GrothendieckRing C) →ₐ[k] k)

theorem theta_left (x : R) : x * theta k α.toLinearMap = α x • theta k α.toLinearMap := by
  apply (theta k).symm.injective
  apply LinearMap.ext
  intro y
  change tau k (y * (x * theta k α.toLinearMap)) = tau k (y * (α x • theta k α.toLinearMap))
  rw [← mul_assoc,tau_theta,mul_smul_comm,map_smul,tau_theta]
  exact (map_mul α y x).trans (mul_comm _ _)

theorem theta_right (x : R) : theta k α.toLinearMap * x = α x • theta k α.toLinearMap := by
  apply (theta k).symm.injective
  apply LinearMap.ext
  intro y
  change tau k (y * (theta k α.toLinearMap * x)) = tau k (y * (α x • theta k α.toLinearMap))
  rw [← mul_assoc,symmetric,mul_smul_comm,map_smul,← mul_assoc,tau_theta,tau_theta]
  exact map_mul α x y

theorem eigen_iff (y : R) :
    (∀ x, x * y = α x • y) ↔ y = tau k y • theta k α.toLinearMap := by
  constructor
  · intro h
    apply (theta k).symm.injective
    apply LinearMap.ext
    intro x
    change tau k (x * y) = tau k (x * (tau k y • theta k α.toLinearMap))
    rw [h,mul_smul_comm,map_smul,map_smul,tau_theta]
    exact mul_comm _ _
  · intro h x
    conv_lhs => rw [h]
    rw [mul_smul_comm,theta_left,smul_comm]
    exact congrArg (α x • ·) h.symm

end CatLib.FusionCenter.CharacterTable
