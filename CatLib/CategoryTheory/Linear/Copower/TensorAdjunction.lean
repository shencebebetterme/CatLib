/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:24:44 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Copower.Generators

/-! # Tensoring by modules is a left adjoint

The values of a map out of `V ⊙ₗ X` at the points of `V` give a linear map
to the linear corepresentable functor of `X`.
-/

@[expose] public section
noncomputable section
namespace CatLib.Copower
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v w
open MonoidalCategory
open scoped ModuleCat TensorProduct
variable {k : Type u} [CommRing k] {C : Type v} [Category.{u} C] [Preadditive C] [Linear k C]
  {V W Z : ModuleCat.{u} k} {X Y Y' : C}
open MonoidalLeftAction
local notation "A" => ModuleCat k
local notation "K" => 𝟙_ (ModuleCat k)
variable [MonoidalLeftAction (ModuleCat.{u} k) C] (p : Generators k C)

open Opposite

def Generators.system : System k C where
  obj V X := V ⊙ₗ X
  ι := p.ι
  universal := p.universal

include p in
theorem ext {f g : V ⊙ₗ X ⟶ Y} (h : ∀ v, p.ι V X v ≫ f = p.ι V X v ≫ g) : f = g :=
  (p.universal V X).hom_ext h

theorem ext_tensor {f g : (V ⊗ W) ⊙ₗ X ⟶ Y}
    (h : ∀ v : V, ∀ w : W, p.ι (V ⊗ W) X (v ⊗ₜ[k] w) ≫ f =
      p.ι (V ⊗ W) X (v ⊗ₜ[k] w) ≫ g) : f = g :=
  p.system.ext_tensor (V := V) (W := W) h

def adjunction (X : C) : actionRight (A) X ⊣ (linearCoyoneda k C).obj (op X) :=
  Adjunction.mkOfHomEquiv (F := actionRight (A) X) (G := (linearCoyoneda k C).obj (op X)) {
    homEquiv V Y := ((p.universal V X).homEquiv (Y' := Y)).toEquiv.trans
      (ModuleCat.homLinearEquiv (S := k) (M := V) (N := ModuleCat.of k (X ⟶ Y))).symm.toEquiv
    homEquiv_naturality_left_symm := by
      intro V W Y f g
      apply ext p
      intro v
      change p.ι V X v ≫ (p.universal V X).desc (f ≫ g).hom =
        p.ι V X v ≫ f ⊵ₗ X ≫ (p.universal W X).desc g.hom
      rw [Universal.fac, p.left_assoc, Universal.fac]
      rfl
    homEquiv_naturality_right := by
      intro V Y Z f g
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun v => ?_
      exact (Category.assoc (p.ι V X v) f g).symm }

include p in
theorem preserves (X : C) : PreservesColimitsOfSize.{u,u} (actionRight (A) X) := by
  let : (actionRight (A) X).IsLeftAdjoint := ⟨_, ⟨adjunction p X⟩⟩
  infer_instance

include p in
theorem additive (X : C) : (actionRight (A) X).Additive where
  map_add := by
    intro V W f g
    apply ext p
    intro v
    change p.ι V X v ≫ (f + g) ⊵ₗ X = p.ι V X v ≫ (f ⊵ₗ X + g ⊵ₗ X)
    rw [p.left, Preadditive.comp_add, p.left, p.left]
    exact map_add _ _ _

end CatLib.Copower
