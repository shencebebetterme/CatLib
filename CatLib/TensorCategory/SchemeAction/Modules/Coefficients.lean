/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:17:12 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Modules.Action

/-! # The coefficient representation is left adjoint to the action in its parameter -/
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
variable {k : Type u} [Field k] {D : Type*} [Category.{u} D] [TensorCategory k D]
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

open Opposite MonoidalLeftAction

def coefficients (X Y : D) : FiniteModuleRep k H where
  V := ModuleCat.of k (Y ⟶ T.obj X)
  ρ := {
    toFun h := Linear.rightComp k Y (s.op X h)
    map_one' := by
      ext f
      exact (congrArg (f ≫ ·) (s.one X)).trans (comp_id _)
    map_mul' h g := by
      ext f
      change f ≫ s.op X (h * g) = (f ≫ s.op X g) ≫ s.op X h
      rw [s.comm.is_comm.comm h g,s.mul,assoc]
    map_zero' := by
      ext f
      change f ≫ s.op X 0 = 0
      rw [map_zero,comp_zero]
    map_add' h g := by
      ext f
      change f ≫ s.op X (h + g) = f ≫ s.op X h + f ≫ s.op X g
      rw [map_add,comp_add]
    commutes' r := by
      ext f
      change f ≫ s.op X (algebraMap k H r) = r • f
      rw [Algebra.algebraMap_eq_smul_one,map_smul,s.one,Linear.comp_smul,comp_id] }

def probe (X : D) : D ⥤ (FiniteModuleRep k H)ᵒᵖ where
  obj Y := op (s.coefficients X Y)
  map {Y Z} f := Quiver.Hom.op (show s.coefficients X Z ⟶ s.coefficients X Y from
    ⟨ModuleCat.ofHom (Linear.leftComp k _ f),fun h g => (assoc f g (s.op X h)).symm⟩)
  map_id Y := by
    apply Quiver.Hom.unop_inj
    exact hom_ext (ModuleCat.hom_ext (LinearMap.ext fun f => id_comp f))
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    exact hom_ext (ModuleCat.hom_ext (LinearMap.ext fun h => assoc f g h))

def represent (X Y : D) (A : (FiniteModuleRep k H)ᵒᵖ) :
    ((s.probe X).obj Y ⟶ A) ≃ (Y ⟶ s.act A.unop X) where
  toFun f := (s.space A.unop X).lift f.unop.hom.hom f.unop.comm
  invFun g := Quiver.Hom.op (show A.unop ⟶ s.coefficients X Y from
    ⟨ModuleCat.ofHom ((Linear.leftComp k _ g).comp (s.ev A.unop X)),fun h v => by
      change g ≫ s.ev A.unop X (A.unop.ρ h v) = (g ≫ s.ev A.unop X v) ≫ s.op X h
      rw [s.ev_comm,assoc]⟩)
  left_inv f := by
    apply Quiver.Hom.unop_inj
    exact hom_ext (ModuleCat.hom_ext (LinearMap.ext fun v =>
      (s.space A.unop X).lift_eval f.unop.hom.hom f.unop.comm v))
  right_inv g := by
    apply s.act_ext
    intro v
    exact (s.space A.unop X).lift_eval _ _ v

variable [FiniteAbelianCategory k D]

def parameter (X : D) : (FiniteModuleRep k H)ᵒᵖ ⥤ D := by
  let := s.action
  exact actionRight _ X

def parameterAdj (X : D) : s.probe X ⊣ s.parameter X :=
  Adjunction.mkOfHomEquiv {
    homEquiv Y A := s.represent X Y A
    homEquiv_naturality_left_symm := fun f g => by
      apply Quiver.Hom.unop_inj
      exact hom_ext (ModuleCat.hom_ext (LinearMap.ext fun v => assoc f g _))
    homEquiv_naturality_right := fun {Y A B} f g => by
      apply s.act_ext
      intro v
      change (s.space B.unop X).lift _ (f ≫ g).unop.comm ≫ _ =
        ((s.space A.unop X).lift _ f.unop.comm ≫ s.map g.unop (𝟙 X)) ≫ s.ev B.unop X v
      rw [assoc,s.map_eval,T.map_id,comp_id]
      exact ((s.space B.unop X).lift_eval _ (f ≫ g).unop.comm v).trans
        ((s.space A.unop X).lift_eval _ f.unop.comm (g.unop.hom.hom v)).symm }

end Family
end SchemeAction
end CatLib