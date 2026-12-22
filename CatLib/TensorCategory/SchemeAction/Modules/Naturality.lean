/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:10:57 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Modules.Constraints

/-! # Naturality and the action triangles -/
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

theorem unit_natural (g : X ⟶ Y) :
    (s.unitor X).inv ≫ s.map (𝟙 _) g = g ≫ (s.unitor Y).inv := by
  apply s.act_ext
  intro r
  change k at r
  rw [assoc,assoc,map_eval]
  change (s.unitor X).inv ≫ s.ev _ X r ≫ _ = _
  rw [s.unitor_inv_assoc,s.unitor_inv,Linear.comp_smul,Linear.smul_comp,← T.η.naturality]
  rfl

variable [FiniteAbelianCategory k D]

theorem assoc_natural {A B : FiniteModuleRep k H} (f : A ⟶ V) (g : B ⟶ W) (i : X ⟶ Y) :
    (s.distributor V W X).inv ≫ s.map (f ⊗ₘ g) i =
      s.map f (s.map g i) ≫ (s.distributor A B Y).inv := by
  apply s.tensor_ext
  intro a b
  rw [assoc,assoc,map_eval,distributor_inv,map_eval_assoc,← T.map_comp_assoc,map_eval,
    T.map_comp,assoc]
  change (s.distributor V W X).inv ≫ s.ev (V ⊗ W) X (f.hom.hom a ⊗ₜ[k] g.hom.hom b) ≫ _ = _
  rw [s.distributor_inv_assoc,← T.μ.naturality]
  rfl

theorem left_triangle (V : FiniteModuleRep k H) (X : D) :
    (s.distributor (𝟙_ _) V X).inv ≫ s.map (λ_ V).inv (𝟙 X) =
      (s.unitor (s.act V X)).hom := by
  rw [← cancel_epi (s.unitor (s.act V X)).inv,Iso.inv_hom_id]
  apply s.act_ext
  intro v
  rw [assoc,assoc,s.map_eval,T.map_id,comp_id,id_comp]
  rw [show (λ_ V).inv.hom.hom v = ((1 : k) ⊗ₜ[k] v) from rfl]
  rw [s.distributor_inv,s.unitor_inv_assoc,one_smul,← T.η.naturality_assoc,T.left_unit,comp_id]
  rfl

theorem right_triangle (V : FiniteModuleRep k H) (X : D) :
    (s.distributor V (𝟙_ _) X).inv ≫ s.map (ρ_ V).inv (𝟙 X) =
      s.map (𝟙 V) (s.unitor X).hom := by
  have ep : Epi (s.map (𝟙 V) (s.unitor X).inv) := epi_of_epi_fac
    (show s.map (𝟙 V) (s.unitor X).hom ≫ s.map (𝟙 V) (s.unitor X).inv = 𝟙 _ by
      rw [s.compose,id_comp,Iso.hom_inv_id,s.map_id])
  rw [← cancel_epi (s.map (𝟙 V) (s.unitor X).inv),s.compose,id_comp,Iso.inv_hom_id,s.map_id]
  apply s.act_ext
  intro v
  rw [assoc,assoc,s.map_eval,T.map_id,comp_id,id_comp]
  rw [show (ρ_ V).inv.hom.hom v = (v ⊗ₜ[k] (1 : k)) from rfl]
  rw [s.distributor_inv,s.map_eval_assoc,← T.map_comp_assoc,s.unitor_inv,one_smul,
    T.right_unit]
  exact comp_id _

end Family
end SchemeAction
end CatLib