/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:40:40 +08:00
-/
module

public import CatLib.TensorCategory.Module.RestrictAction
public import CatLib.TensorCategory.Module.ActionDualAdjunction
public import CatLib.CategoryTheory.Linear.UnitHom
public import CatLib.Models.FiniteVectorSpaces

/-! # The vector spaces Hom(m, X ⊙ m)

These spaces form a lax monoidal functor. The comparison is composition
in the module category, with the action associator inserted. For a simple
projective generator it will recover a fiber functor (EGNO 7.12.24).
-/

@[expose] public section
noncomputable section
namespace CatLib.OrbitHom
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open Functor.LaxMonoidal
open scoped MonoidalLeftAction TensorProduct CatLib.FiniteVectorSpaces
set_option backward.isDefEq.respectTransparency false

universe u w
variable (k : Type u) [Field k] {M : Type w} [Category.{u} M] [Abelian M] [Linear k M]

section
variable [LocallyFinite k M]

/-- The finite-dimensional version of the linear coyoneda functor. -/
def hom (m : M) : M ⥤ FGModuleCat.{u} k where
  obj Y := FGModuleCat.of k (m ⟶ Y)
  map f := FGModuleCat.ofHom (Linear.rightComp k m f)
  map_id _ := by ext p; exact Category.comp_id p
  map_comp f g := by ext p; exact (Category.assoc p f g).symm

instance (m : M) : (hom k m).Additive where
  map_add := by intro X Y f g; ext p; exact Preadditive.comp_add _ _ _ p f g

instance (m : M) : (hom k m).Linear k where
  map_smul := by intro X Y f r; ext p; exact Linear.comp_smul _ _ _ p r f
end

variable (C : Type*) [Category.{u} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalLeftAction C M] [LinearModuleCategory C M k] (m : M)

/-- The value at X represents maps from the basepoint to X acting on it. -/
def functor : C ⥤ FGModuleCat.{u} k := actionRight C m ⋙ hom k m

/-- Compose a map to a translate with the translate of a second map. -/
def comparison (X : C) (n : M) :
    (functor k C m).obj X ⊗ (hom k m).obj n ⟶ (hom k m).obj (X ⊙ₗ n) :=
  FGModuleCat.ofHom (TensorProduct.lift {
    toFun v := (Linear.leftComp k _ v).comp ((actionLeft M X).mapLinearMap k)
    map_add' := by intro v w; ext f; exact Preadditive.add_comp _ _ _ v w (X ⊴ₗ f)
    map_smul' := by intro r v; ext f; exact Linear.smul_comp _ _ _ r v (X ⊴ₗ f) })

variable {C}

omit [Abelian M] [Abelian C] in
theorem comparison_natural {X Y : C} {n p : M} (f : X ⟶ Y) (g : n ⟶ p)
    (a : m ⟶ X ⊙ₗ m) (b : m ⟶ n) :
    (a ≫ f ⊵ₗ m) ≫ Y ⊴ₗ (b ≫ g) = (a ≫ X ⊴ₗ b) ≫ (f ⊙ₗₘ g) := by
  rw [actionHom_def, actionHomRight_comp, Category.assoc, Category.assoc, action_exchange_assoc]

variable (C)

/-- The monoidal product sends a pair of maps to their successive composite. -/
def product (X Y : C) : (functor k C m).obj X ⊗ (functor k C m).obj Y ⟶
    (functor k C m).obj (X ⊗ Y) :=
  comparison k C m X (Y ⊙ₗ m) ≫ (hom k m).map (αₗ X Y m).inv

instance lax : (functor k C m).LaxMonoidal := Functor.LaxMonoidal.ofTensorHom
  (ε := FGModuleCat.ofHom (LinearMap.toSpanSingleton k _ (λₗ[C] m).inv))
  (μ := product k C m)
  (μ_natural := by
    intro X Z Y W f g
    apply FGModuleCat.hom_ext
    refine TensorProduct.ext' fun a b => ?_
    change ((a ≫ f ⊵ₗ m) ≫ Z ⊴ₗ (b ≫ g ⊵ₗ m)) ≫ (αₗ Z W m).inv =
      ((a ≫ X ⊴ₗ b) ≫ (αₗ X Y m).inv) ≫ (f ⊗ₘ g) ⊵ₗ m
    have h := actionAssocIso_inv_naturality f g (𝟙 m)
    simp only [actionHom_id] at h
    rw [comparison_natural, Category.assoc, h]
    simp only [Category.assoc])
  (associativity := by
    intro X Y Z
    apply FGModuleCat.hom_ext
    refine TensorProduct.ext_threefold fun a b c => ?_
    change ((((a ≫ X ⊴ₗ b) ≫ (αₗ X Y m).inv) ≫ (X ⊗ Y) ⊴ₗ c) ≫
      (αₗ (X ⊗ Y) Z m).inv) ≫ (α_ X Y Z).hom ⊵ₗ m =
        (a ≫ X ⊴ₗ ((b ≫ Y ⊴ₗ c) ≫ (αₗ Y Z m).inv)) ≫ (αₗ X (Y ⊗ Z) m).inv
    simp only [Category.assoc, actionAssociator_hom, tensor_actionHomRight,
      actionHomRight_comp, Iso.inv_hom_id_assoc]
    erw [Iso.inv_hom_id_assoc])
  (left_unitality := by
    intro X
    apply FGModuleCat.hom_ext
    refine TensorProduct.ext' fun r a => ?_
    change r • a = (((r • (λₗ[C] m).inv) ≫ (𝟙_ C) ⊴ₗ a) ≫
      (αₗ (𝟙_ C) X m).inv) ≫ (λ_ X).hom ⊵ₗ m
    simp only [leftUnitor_actionHom, Category.assoc, Iso.inv_hom_id_assoc,
      Linear.smul_comp, ← actionUnitIso_hom_naturality])
  (right_unitality := by
    intro X
    apply FGModuleCat.hom_ext
    refine TensorProduct.ext' fun a r => ?_
    change r • a = ((a ≫ X ⊴ₗ (r • (λₗ[C] m).inv)) ≫
      (αₗ X (𝟙_ C) m).inv) ≫ (ρ_ X).hom ⊵ₗ m
    have sm : X ⊴ₗ (r • (λₗ[C] m).inv) = r • X ⊴ₗ (λₗ[C] m).inv :=
      (actionLeft M X).map_smul r _
    erw [sm, rightUnitor_actionHom, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      Linear.smul_comp, actionHomRight_inv_hom, Linear.comp_smul, Category.comp_id])

end CatLib.OrbitHom
