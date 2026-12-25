/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:24:04 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Copower.Action

/-! # Actions realized by copowers

On modules the universal family is `v ↦ (w ↦ v ⊗ₜ w)`. Keeping this
case explicit allows use of the ordinary self-action.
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

/-- The inclusions of points and their compatibility with an existing action. -/
structure Generators (k : Type u) [CommRing k] (C : Type v) [Category.{u} C]
    [Preadditive C] [Linear k C] [MonoidalLeftAction (ModuleCat.{u} k) C] where
  ι (V : ModuleCat.{u} k) (X : C) : V →ₗ[k] (X ⟶ V ⊙ₗ X)
  universal (V : ModuleCat.{u} k) (X : C) : Universal (ι V X)
  left ⦃V W : ModuleCat.{u} k⦄ (f : V ⟶ W) (X : C) (v : V) :
    ι V X v ≫ f ⊵ₗ X = ι W X (f v)
  right (V : ModuleCat.{u} k) ⦃X Y : C⦄ (f : X ⟶ Y) (v : V) :
    ι V X v ≫ V ⊴ₗ f = f ≫ ι V Y v
  assoc (V W : ModuleCat.{u} k) (X : C) (v : V) (w : W) :
    ι (V ⊗ W) X (v ⊗ₜ[k] w) ≫ (αₗ V W X).hom = ι W X w ≫ ι V (W ⊙ₗ X) v
  unit (X : C) (r : k) : ι (𝟙_ (ModuleCat k)) X r ≫ (λₗ[ModuleCat k] X).hom = r • 𝟙 X

attribute [reassoc] Generators.left Generators.right Generators.assoc Generators.unit

def System.generators (p : System k C) :
    letI := p.action
    Generators k C := by
  letI := p.action
  exact {
    ι := p.ι
    universal := p.universal
    left := fun _ _ f X v => (p.ι_map f (𝟙 X) v).trans (id_comp _)
    right := fun V _ _ f v => p.ι_map (𝟙 V) f v
    assoc := fun _ _ X v w => p.ι_assoc v w X
    unit := fun X r => p.ι_unit r X }

/-- In the self-action, tensor on the left by a vector. -/
def pure (V W : ModuleCat.{u} k) : V →ₗ[k] (W ⟶ V ⊗ W) :=
  (ModuleCat.homLinearEquiv (S := k)).symm.toLinearMap.comp (TensorProduct.mk k V W)

theorem pure_universal (V W : ModuleCat.{u} k) : Universal (pure V W) := by
  intro Y b
  let f : V ⊗ W ⟶ Y := ModuleCat.ofHom
    (TensorProduct.lift ((ModuleCat.homLinearEquiv (S := k)).toLinearMap.comp b))
  refine ⟨f, fun v => ModuleCat.hom_ext (LinearMap.ext fun w => rfl), ?_⟩
  intro g h
  apply ModuleCat.hom_ext
  exact TensorProduct.ext' fun v w => congrArg (fun p => p.hom w) (h v)

def standard (k : Type u) [CommRing k] : Generators k (ModuleCat.{u} k) where
  ι := pure
  universal := pure_universal
  left _ _ _ _ _ := rfl
  right _ _ _ _ _ := rfl
  assoc _ _ _ _ _ := rfl
  unit _ r := ModuleCat.hom_ext (LinearMap.ext fun v => TensorProduct.lid_tmul v r)

end CatLib.Copower
