/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:02:31 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Modules.Expansion

/-! # Separate equivariance of the lifted family -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace SchemeAction
open Bimonad.Induced Functor.OplaxMonoidal
variable {k : Type u} [Field k] {D : Type*} [Category* D] [TensorCategory k D]
  {T : Monad D} [IsBimonad T]
local notation "K" => T.obj (𝟙_ D)
local notation "U" => 𝟙_ D
local notation "F" => T.toFunctor
open scoped TensorProduct
variable {H : Type u} [Ring H] [HopfAlgebra k H]
variable {V W : FiniteModuleRep k H} (s : Family k H T)
namespace Family
open FiniteModuleRep Preadditive
variable {X Y : D}

variable (f : V.V ⊗[k] W.V →ₗ[k] (Y ⟶ T.obj X))
    (r : ∀ h x, f ((tensor V W).ρ h x) = f x ≫ s.op X h)

def liftTwo : V.V →ₗ[k] W.V →ₗ[k] (Y ⟶ T.obj (T.obj X)) :=
  LinearMap.mk₂ k (s.prolong f)
    (by
      intro a b w
      apply s.toFunctions.double_ext s.composition
      intro h
      rw [add_comp,s.prolong_apply,s.prolong_apply,s.prolong_apply,map_add,
        TensorProduct.add_tmul,map_add])
    (by
      intro c v w
      apply s.toFunctions.double_ext s.composition
      intro h
      rw [Linear.smul_comp,s.prolong_apply,s.prolong_apply,map_smul,← TensorProduct.smul_tmul',map_smul])
    (by
      intro v a b
      apply s.toFunctions.double_ext s.composition
      intro h
      rw [add_comp,s.prolong_apply,s.prolong_apply,s.prolong_apply,TensorProduct.tmul_add,map_add])
    (by
      intro c v w
      apply s.toFunctions.double_ext s.composition
      intro h
      rw [Linear.smul_comp,s.prolong_apply,s.prolong_apply,TensorProduct.tmul_smul,map_smul])

theorem prolong_outer (v : V.V) (w : W.V) (h : H) :
    s.prolong f (V.ρ h v) w = s.prolong f v w ≫ s.op _ h := by
  apply s.toFunctions.double_ext s.composition
  intro g
  rw [assoc,← assoc (s.op _ h),← s.mul,s.prolong_apply,s.prolong_apply,
    s.comm.is_comm.comm h g,map_mul,Module.End.mul_apply]

include r in
theorem prolong_inner (v : V.V) (w : W.V) (h : H) :
    s.prolong f v (W.ρ h w) = s.prolong f v w ≫ T.map (s.op _ h) := by
  apply s.toFunctions.double_ext s.composition
  intro g
  rw [assoc,s.toFunctions.natural_assoc,s.prolong_apply]
  exact (LinearMap.congr_fun (LinearMap.congr_fun (s.prolong_two f r v w) g) h).symm

theorem prolong_unique (v : V.V) (w : W.V) (p : Y ⟶ T.obj (T.obj X))
    (t : ∀ g, p ≫ s.op _ g ≫ T.μ.app X = f (V.ρ g v ⊗ₜ[k] w)) :
    p = s.prolong f v w :=
  s.toFunctions.double_ext s.composition fun g => (t g).trans (s.prolong_apply f v w g).symm

end Family
end SchemeAction
end CatLib