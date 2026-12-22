/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:04:01 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Modules.Iterated

/-! # The product comparison for arbitrary finite modules -/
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

variable [FiniteAbelianCategory k D] (P : Points W (s.op X))
  (Q : Points V (s.op P.obj))

def merged : V.V ⊗[k] W.V →ₗ[k] (Q.obj ⟶ T.obj X) := by
  let := s.additive
  let := s.linear
  exact TensorProduct.lift (LinearMap.mk₂ k
    (fun v w => Q.eval v ≫ T.map (P.eval w) ≫ T.μ.app X)
    (by intros; simp [add_comp])
    (by intros; simp [Linear.smul_comp])
    (by intros; simp [comp_add,add_comp])
    (by intros; simp [Linear.smul_comp,Linear.comp_smul]))

omit [FiniteAbelianCategory k D] in
theorem merged_tmul (v : V.V) (w : W.V) :
    s.merged P Q (v ⊗ₜ[k] w) = Q.eval v ≫ T.map (P.eval w) ≫ T.μ.app X := rfl

omit [FiniteAbelianCategory k D] in
theorem merged_comm (h : H) (x : V.V ⊗[k] W.V) :
    s.merged P Q ((tensor V W).ρ h x) = s.merged P Q x ≫ s.op X h := by
  induction x with
  | add x y a b => rw [map_add,map_add,map_add,add_comp,a,b]
  | tmul v w =>
    obtain ⟨n,u,z,r,d⟩ := s.product h
    rw [tensor_ρ_apply_tmul,r,map_sum,map_sum,merged_tmul,assoc,assoc,d,comp_sum,comp_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [TensorProduct.map_tmul,eval_apply,eval_apply,merged_tmul,Q.comm,P.comm,T.map_comp,assoc,
      assoc,s.toFunctions.natural_assoc]

def together : Points (V ⊗ W) (s.op X) where
  obj := Q.obj
  eval := s.merged P Q
  comm := s.merged_comm P Q
  universal {Y} f r := by
    obtain ⟨g,eg,w⟩ := s.iterated P Q f r
    refine ⟨g,?_,fun z h => w z (fun v u => h (v ⊗ₜ[k] u))⟩
    intro x
    change g ≫ s.merged P Q x = f x
    change V.V ⊗[k] W.V at x
    induction x with
    | tmul v u => exact eg v u
    | add x y a b => rw [map_add,comp_add,a,b,map_add]

end Family
end SchemeAction
end CatLib