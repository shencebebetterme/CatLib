/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:26:48 +08:00
-/
module

public import CatLib.FusionCategory.ModuleCoinduction.Lineator
public import CatLib.TensorCategory.Module.ModuleFunctorLinear

/-! # The right adjunction for coinduction

The counit evaluates at the tensor unit. To lift a natural transformation
to a module transformation, insert the given module lineator at each object.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleCoinduction
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
attribute [local instance] Abelian.hasFiniteBiproducts

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  {M N : Type*} [Category* M] [Category* N] [Abelian M] [Abelian N] [Linear ℂ M] [Linear ℂ N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  [LinearModuleCategory C M ℂ] [LinearModuleCategory C N ℂ]
  (F : M ⥤ N) [F.Additive] [F.Linear ℂ]

def counit : (coind C F).toFunctor ⟶ F where
  app m := (λₗ[C] (obj C F m)).inv ≫ ev C F m (𝟙_ C) ≫ F.map (λₗ[C] m).hom
  naturality {m n} f := by
    dsimp only [coind,functor]
    rw [← actionUnitIso_inv_naturality_assoc,map_ev'_assoc,
      ← F.map_comp, ← actionUnitIso_hom_naturality]
    simp [Category.assoc]

@[reassoc] theorem left_counit (X : C) (m : M) :
    left C F X m ≫ (counit C F).app (X ⊙ₗ m) = ev C F m X := by
  change left C F X m ≫ (λₗ[C] _).inv ≫ ev C F (X ⊙ₗ m) (𝟙_ C) ≫ F.map (λₗ[C] _).hom = _
  rw [← actionUnitIso_inv_naturality_assoc,left_ev_assoc,← F.map_comp,← leftUnitor_actionHom,
    ← ev_nat C F m (λ_ X).hom,leftUnitor_actionHom]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]

@[reassoc] theorem apply_ev {m : M} {n : N} (f : n ⟶ obj C F m) (X : C) :
    X ⊴ₗ f ≫ ev C F m X = (equiv C F m n f).app X := (app C F m f X).symm

variable (G : ModuleFunctor C M N)

def promoteApp (t : G.toFunctor ⟶ F) (m : M) : G.toFunctor.obj m ⟶ obj C F m :=
  lift C F (m := m) (fun X => μₗ G.toFunctor X m ≫ t.app (X ⊙ₗ m)) (by
    intro X Y g
    rw [μₗ_naturality_left_assoc,t.naturality,Category.assoc])

@[reassoc] theorem promote_ev (t : G.toFunctor ⟶ F) (m : M) (X : C) :
    X ⊴ₗ promoteApp C F G t m ≫ ev C F m X = μₗ G.toFunctor X m ≫ t.app (X ⊙ₗ m) := by
  unfold promoteApp
  rw [apply_ev,lift,Equiv.apply_symm_apply]

def promote (t : G.toFunctor ⟶ F) : G ⟶ coind C F where
  hom := {
    app := promoteApp C F G t
    naturality := by
      intro m n f
      apply ext C F
      intro X
      simp only [coind,functor,actionHomRight_comp,Category.assoc,map_ev',promote_ev,
        promote_ev_assoc,μₗ_naturality_right_assoc,t.naturality] }
  comm := by
    intro X m
    apply ext C F
    intro T
    change T ⊴ₗ (μₗ G.toFunctor X m ≫ promoteApp C F G t (X ⊙ₗ m)) ≫ ev C F (X ⊙ₗ m) T =
      T ⊴ₗ (X ⊴ₗ promoteApp C F G t m ≫ left C F X m) ≫ _
    rw [actionHomRight_comp,Category.assoc,actionHomRight_comp,Category.assoc,left_ev,nested_assoc]
    rw [promote_ev,promote_ev_assoc,← t.naturality,μₗ_associativity_assoc,Iso.inv_hom_id_assoc]

def homEquiv : (G ⟶ coind C F) ≃ₗ[ℂ] (G.toFunctor ⟶ F) where
  toFun t := t.hom ≫ counit C F
  invFun := promote C F G
  left_inv t := by
    apply ModuleFunctor.Hom.ext
    ext m
    apply ext C F
    intro X
    change X ⊴ₗ promoteApp C F G (t.hom ≫ counit C F) m ≫ _ = _
    rw [promote_ev]
    change μₗ G.toFunctor X m ≫ t.hom.app (X ⊙ₗ m) ≫ (counit C F).app _ = _
    rw [reassoc_of% t.comm]
    exact congrArg (X ⊴ₗ t.hom.app m ≫ ·) (left_counit C F X m)
  right_inv t := by
    ext m
    change promoteApp C F G t m ≫ (λₗ[C] (obj C F m)).inv ≫ ev C F m (𝟙_ C) ≫
      F.map (λₗ[C] m).hom = _
    rw [← actionUnitIso_inv_naturality_assoc,promote_ev_assoc,← t.naturality,
      ← Category.assoc _ (G.toFunctor.map _),← μₗ_unitality]
    simp
  map_add' t s := Preadditive.add_comp _ _ _ _ _ _
  map_smul' a t := Linear.smul_comp _ _ _ a t.hom _

end CatLib.ModuleCoinduction
