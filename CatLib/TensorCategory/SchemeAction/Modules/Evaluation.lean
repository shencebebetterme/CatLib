/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:04:45 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Modules.ActionProduct

/-! # The action evaluated against covectors -/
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

def space (V : FiniteModuleRep k H) (X : D) : Points V (s.op X) := by
  let := s.finite
  exact points _ _

abbrev act (V : FiniteModuleRep k H) (X : D) := (s.space V X).obj

abbrev ev (V : FiniteModuleRep k H) (X : D) : V.V →ₗ[k] (s.act V X ⟶ T.obj X) :=
  (s.space V X).eval

@[reassoc] theorem ev_comm (v : V.V) (h : H) :
    s.ev V X (V.ρ h v) = s.ev V X v ≫ s.op X h :=
  (s.space V X).comm _ _

theorem act_ext {f g : Y ⟶ s.act V X}
    (h : ∀ v, f ≫ s.ev V X v = g ≫ s.ev V X v) : f = g := (s.space V X).ext h

theorem tensor_ext {f g : Y ⟶ s.act (V ⊗ W) X}
    (h : ∀ (v : V.V) (w : W.V), f ≫ s.ev (V ⊗ W) X (v ⊗ₜ[k] w) =
      g ≫ s.ev (V ⊗ W) X (v ⊗ₜ[k] w)) : f = g := by
  apply s.act_ext
  intro t
  change V.V ⊗[k] W.V at t
  induction t with
  | tmul v w => exact h v w
  | add x y a b => rw [map_add,comp_add,comp_add,a,b]

/-- A map of the original modules induces a pullback of covectors. -/
def map (f : W ⟶ V) (g : X ⟶ Y) : s.act V X ⟶ s.act W Y :=
  (s.space W Y).lift ((Linear.rightComp k (s.act V X) (T.map g)).comp
    ((s.ev V X).comp f.hom.hom)) (by
      intro h w
      change s.ev V X (f.hom.hom (W.ρ h w)) ≫ T.map g = (s.ev V X _ ≫ T.map g) ≫ s.op Y h
      rw [f.comm,s.ev_comm,assoc,assoc,s.toFunctions.natural])

@[reassoc] theorem map_eval (f : W ⟶ V) (g : X ⟶ Y) (w : W.V) :
    s.map f g ≫ s.ev W Y w = s.ev V X (f.hom.hom w) ≫ T.map g :=
  (s.space W Y).lift_eval _ _ _

@[simp] theorem map_id (V : FiniteModuleRep k H) (X : D) :
    s.map (𝟙 V) (𝟙 X) = 𝟙 _ := by
  apply s.act_ext
  intro v
  rw [map_eval,T.map_id,comp_id,id_comp]
  rfl

@[reassoc] theorem compose {Z : D} {A : FiniteModuleRep k H}
    (f : W ⟶ V) (g : A ⟶ W) (i : X ⟶ Y) (j : Y ⟶ Z) :
    s.map f i ≫ s.map g j = s.map (g ≫ f) (i ≫ j) := by
  apply s.act_ext
  intro z
  rw [assoc,map_eval,map_eval_assoc,map_eval,T.map_comp]
  rfl

end Family
end SchemeAction
end CatLib