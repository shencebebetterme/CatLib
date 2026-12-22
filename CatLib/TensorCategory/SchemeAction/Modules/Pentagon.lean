/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:12:32 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Modules.Naturality

/-! # Coherence of the action on covectors -/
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

variable [FiniteAbelianCategory k D]

theorem pentagon (A B C : FiniteModuleRep k H) (X : D) :
    (s.distributor A B (s.act C X)).inv ≫ (s.distributor (A ⊗ B) C X).inv ≫
      s.map (α_ A B C).inv (𝟙 X) =
    s.map (𝟙 A) (s.distributor B C X).inv ≫ (s.distributor A (B ⊗ C) X).inv := by
  apply s.tensor_ext
  intro a z
  change B.V ⊗[k] C.V at z
  induction z with
  | add x y h i => rw [TensorProduct.tmul_add,map_add,comp_add,comp_add,h,i]
  | tmul b c =>
    rw [assoc,assoc,s.map_eval,T.map_id,comp_id,assoc,s.distributor_inv,
      s.map_eval_assoc,← T.map_comp_assoc,s.distributor_inv,T.map_comp,T.map_comp]
    rw [show (α_ A B C).inv.hom.hom (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
      ((a ⊗ₜ[k] b) ⊗ₜ[k] c) from rfl]
    rw [s.distributor_inv,s.distributor_inv_assoc,← T.μ.naturality_assoc]
    simp only [Functor.comp_map,assoc,T.assoc]
    rfl

end Family
end SchemeAction
end CatLib