/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:01:44 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Modules.Shear
public import CatLib.TensorCategory.SchemeAction.Modules.Preservation
public import CatLib.TensorCategory.SchemeAction.Family

/-! # Lifting a family along multiplication with both coordinates specified -/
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

def two (p : Y ⟶ T.obj (T.obj X)) : H →ₗ[k] H →ₗ[k] (Y ⟶ T.obj X) := by
  let := s.additive
  let := s.linear
  exact LinearMap.mk₂ k (fun h g =>
    p ≫ s.op _ h ≫ T.map (s.op X g) ≫ T.μ.app X)
    (by intros; simp [comp_add,add_comp])
    (by intros; simp [Linear.smul_comp,Linear.comp_smul])
    (by intros; simp [comp_add,add_comp])
    (by intros; simp [Linear.smul_comp,Linear.comp_smul])

variable (f : V.V ⊗[k] W.V →ₗ[k] (Y ⟶ T.obj X))
    (r : ∀ h x, f ((tensor V W).ρ h x) = f x ≫ s.op X h)

def shifts (v : V.V) (w : W.V) : H →ₗ[k] H →ₗ[k] (Y ⟶ T.obj X) :=
  (TensorProduct.curry f).compl₁₂ (V.eval v) (W.eval w)

def prolong (v : V.V) (w : W.V) : Y ⟶ T.obj (T.obj X) :=
  (s.composition X Y ((f.comp ((TensorProduct.mk k V.V W.V).flip w)).comp (V.eval v))).choose

theorem prolong_apply (v : V.V) (w : W.V) (h : H) :
    s.prolong f v w ≫ s.op _ h ≫ T.μ.app X = f (V.ρ h v ⊗ₜ[k] w) :=
  (s.composition X Y ((f.comp ((TensorProduct.mk k V.V W.V).flip w)).comp
    (V.eval v))).choose_spec.1 h

theorem prolong_mul (v : V.V) (w : W.V) :
    s.prolong f v w ≫ T.μ.app X = f (v ⊗ₜ[k] w) := by
  simpa only [s.one,id_comp,map_one,Module.End.one_apply] using s.prolong_apply f v w 1

include r in
theorem prolong_two (v : V.V) (w : W.V) :
    s.two (s.prolong f v w) = shifts f v w := by
  apply shear_ext
  intro x y
  obtain ⟨n,u,z,d,m⟩ := s.product y
  refine ⟨n,u,z,d,?_⟩
  change ∑ j, s.prolong f v w ≫ s.op _ (x * u j) ≫ T.map (s.op X (z j)) ≫ T.μ.app X =
    ∑ j, f (V.ρ (x * u j) v ⊗ₜ[k] W.ρ (z j) w)
  have e := r y (V.ρ x v ⊗ₜ[k] w)
  rw [tensor_ρ_apply_tmul,d,map_sum,map_sum] at e
  rw [← s.prolong_apply,assoc,assoc,m,comp_sum,comp_sum] at e
  refine Eq.trans (Finset.sum_congr rfl ?_) (e.symm.trans (Finset.sum_congr rfl ?_))
  · intro j _
    rw [s.mul,assoc]
  · intro j _
    rw [TensorProduct.map_tmul,eval_apply,eval_apply,show x * u j = u j * x from
      s.comm.is_comm.comm _ _,map_mul,Module.End.mul_apply]

end Family
end SchemeAction
end CatLib