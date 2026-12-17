/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 00:29:08 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExactModuleConverse

/-! # Module functors out of the regular module category

Evaluation gives `Fun_C(C,M) ≌ M`, with inverse `m ↦ (X ↦ X ⊙ m)`.
This is the regular-module case of the dual-category construction in EGNO §7.12.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]

/-- Inverting an equivariant natural isomorphism preserves its lineator square. -/
theorem IsModuleNatTrans.inv {N : Type*} [Category* N] [MonoidalLeftAction C N]
    {F G : M ⥤ N} [F.LeftLinear C] [G.LeftLinear C] (e : F ≅ G) (h : IsModuleNatTrans C e.hom) :
    IsModuleNatTrans C e.inv := by
  intro X m
  apply (cancel_mono (e.hom.app (X ⊙ₗ m))).mp
  rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Category.assoc, h X m]
  rw [← Category.assoc, ← actionHomRight_comp, Iso.inv_hom_id_app,
    actionHomRight_id, Category.id_comp]

namespace ModuleFunctor
variable (C M)

/-- Evaluation sends an equivariant map `α : F ⟶ G` to its component `α_𝟙`. -/
def evaluateUnit : ModuleFunctor C C M ⥤ M where
  obj F := F.toFunctor.obj (𝟙_ C)
  map f := f.hom.app (𝟙_ C)

/-- The action embeds a module object as the module functor `X ↦ X ⊙ m`. -/
def regularAction : M ⥤ ModuleFunctor C C M where
  obj m := actionRightModuleFunctor m
  map {m n} f := {
    hom := {
      app X := X ⊴ₗ f
      naturality X Y g := (action_exchange g f).symm }
    comm := by
      intro X Y
      change (αₗ X Y m).inv ≫ (X ⊗ Y) ⊴ₗ f = X ⊴ₗ Y ⊴ₗ f ≫ (αₗ X Y n).inv
      simp }
  map_id m := by apply Hom.ext; ext X; exact actionHomRight_id X m
  map_comp f g := by apply Hom.ext; ext X; exact actionHomRight_comp X f g

variable {C M}

/-- The component `X ⊙ F(𝟙) ≅ F(X)` is the lineator followed by `F(ρ_X)`. -/
def regularComparison (F : ModuleFunctor C C M) :
    (actionRightModuleFunctor (F.toFunctor.obj (𝟙_ C)) : ModuleFunctor C C M) ≅ F := by
  let e : (actionRightModuleFunctor (F.toFunctor.obj (𝟙_ C))).toFunctor ≅ F.toFunctor :=
    NatIso.ofComponents (fun X => μₗIso F.toFunctor X (𝟙_ C) ≪≫ F.toFunctor.mapIso (ρ_ X))
      (by intro X Y f
          change f ⊵ₗ _ ≫ μₗ F.toFunctor Y _ ≫ F.toFunctor.map (ρ_ Y).hom =
            (μₗ F.toFunctor X _ ≫ F.toFunctor.map (ρ_ X).hom) ≫ F.toFunctor.map f
          rw [μₗ_naturality_left_assoc, Category.assoc, ← F.toFunctor.map_comp, ← F.toFunctor.map_comp]
          congr 2
          exact rightUnitor_naturality f)
  have h : IsModuleNatTrans C e.hom := by
    intro X Y
    change (αₗ X Y _).inv ≫ μₗ F.toFunctor (X ⊗ Y) _ ≫ F.toFunctor.map (ρ_ (X ⊗ Y)).hom =
      X ⊴ₗ (μₗ F.toFunctor Y _ ≫ F.toFunctor.map (ρ_ Y).hom) ≫ μₗ F.toFunctor X Y
    rw [rightUnitor_tensor_hom, F.toFunctor.map_comp, actionHomRight_comp, Category.assoc]
    have assoc := μₗ_associativity F.toFunctor X Y (𝟙_ C)
    change _ ≫ F.toFunctor.map (α_ X Y (𝟙_ C)).hom = _ at assoc
    rw [← Category.assoc (μₗ F.toFunctor (X ⊗ Y) _), assoc]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, μₗ_naturality_right]
    rfl
  exact isoMk e h (h.inv e)

variable (C M)

/-- Evaluation at the unit is an equivalence `Fun_C(C,M) ≌ M` for any left action. -/
def regularEquivalence : ModuleFunctor C C M ≌ M :=
  CategoryTheory.Equivalence.mk (evaluateUnit C M) (regularAction C M)
    (NatIso.ofComponents (F := evaluateUnit C M ⋙ regularAction C M) (G := 𝟭 _)
      (fun F => regularComparison F) (by
      intro F G f
      apply Hom.ext
      ext X
      change X ⊴ₗ f.hom.app (𝟙_ C) ≫ μₗ G.toFunctor X _ ≫ G.toFunctor.map (ρ_ X).hom =
        (μₗ F.toFunctor X _ ≫ F.toFunctor.map (ρ_ X).hom) ≫ f.hom.app X
      rw [← Category.assoc, ← f.comm, Category.assoc, Category.assoc, f.hom.naturality])).symm
    (NatIso.ofComponents (fun m => λₗ[C] m) (by intro m n f; exact (actionUnitIso_hom_naturality f).symm))

end ModuleFunctor
end CatLib
