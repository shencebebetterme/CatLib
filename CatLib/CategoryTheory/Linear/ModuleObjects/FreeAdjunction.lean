/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:32:31 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Free
public import Mathlib.CategoryTheory.Adjunction.Basic

/-! # The regular copower is left adjoint to forgetting the action
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [Ring K] [Algebra k K]
  {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [Linear k C] [Linear k D]

namespace DualFamily
variable (p : DualFamily k K) [HasFiniteBiproducts C] [HasCokernels C] {X Y Z : C} {M : ModuleObjects k K C}

/-- Underlying map of the equivariant extension. -/
def induceHom (f : X ⟶ M.obj) : p.obj X ⟶ M.obj :=
  p.desc ((Linear.leftComp k _ f).comp
    ((End.linearEquiv (R := k)).toLinearMap.comp M.ρ.toLinearMap))

@[reassoc] theorem ι_induceHom (f : X ⟶ M.obj) (a : K) :
    p.ι X a ≫ p.induceHom (M := M) f = f ≫ (M.ρ a).asHom := p.ι_desc _ _

def induce (f : X ⟶ M.obj) : p.freeObj X ⟶ M :=
  ⟨p.induceHom (M := M) f, fun a => by
    apply p.hom_ext
    intro b
    change _ ≫ p.left X a ≫ _ = _
    rw [ι_left_assoc, ι_induceHom, map_mul, End.mul_asHom, ι_induceHom_assoc]⟩

@[reassoc] theorem ι_induce (f : X ⟶ M.obj) (a : K) :
    p.ι X a ≫ hom (p.induce (M := M) f) = f ≫ (M.ρ a).asHom :=
  p.ι_induceHom f a

@[reassoc] theorem ι_one_induce (f : X ⟶ M.obj) :
    p.ι X 1 ≫ hom (p.induce (M := M) f) = f := by
  rw [ι_induce, map_one, End.one_asHom, comp_id]

@[reassoc] theorem ι_hom (f : p.freeObj X ⟶ M) (a : K) :
    p.ι X 1 ≫ hom f ≫ (M.ρ a).asHom = p.ι X a ≫ hom f := by
  rw [← comm]
  change _ ≫ p.left X a ≫ _ = _
  rw [ι_left_assoc, mul_one]

def freeHom (X : C) (M : ModuleObjects k K C) : (p.freeObj X ⟶ M) ≃ (X ⟶ M.obj) where
  toFun f := p.ι X 1 ≫ hom f
  invFun := p.induce
  left_inv f := ext (p.hom_ext (fun v => by
    rw [ι_induce, assoc, ι_hom]))
  right_inv f := p.ι_one_induce f

variable (C) in
/-- The assignment K ⊗ X with its regular action gives the left adjoint. -/
def adjunction : p.free C ⊣ forget k K C :=
  Adjunction.mkOfHomEquiv {
    homEquiv := p.freeHom
    homEquiv_naturality_left_symm := by
      intro X Y M f g
      apply ext
      apply p.hom_ext
      intro v
      change _ ≫ hom (p.induce (M := M) (f ≫ g)) =
        _ ≫ p.map f ≫ hom (p.induce (M := M) g)
      rw [ι_induce, ι_map_assoc, ι_induce, assoc]
    homEquiv_naturality_right := fun _ _ => (assoc _ _ _).symm }

end DualFamily

end CatLib.ModuleObjects
