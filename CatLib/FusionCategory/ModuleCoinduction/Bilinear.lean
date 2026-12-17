/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:33:46 +08:00
-/
module

public import CatLib.FusionCategory.ModuleCoinduction.Right
public import CatLib.FusionCategory.ReverseTensor

/-! # Right adjoint to forgetting left equivariance

Coinduction on a right module functor produces a bimodule functor.
Its adjunction specializes the plain module adjunction by requiring
the natural transformations on both sides to respect the right action.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleCoinduction
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  MonoidalRightAction.monoidalOppositeRightAction

variable (C D : Type*) [Category* C] [Category* D] [FusionCategory ℂ C] [MonoidalCategory D] [RigidCategory D]
  [Fintype (SimpleClass C)]
  {M N : Type*} [Category* M] [Category* N] [Abelian M] [Abelian N] [Linear ℂ M] [Linear ℂ N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  [LinearModuleCategory C M ℂ] [LinearModuleCategory C N ℂ]
  [MonoidalRightAction D M] [MonoidalRightAction D N]
  [bM : BimoduleCategory C D M] [bN : BimoduleCategory C D N]
  (F : ModuleFunctor Dᴹᵒᵖ M N) [F.toFunctor.Additive] [F.toFunctor.Linear ℂ]

local notation "U" => F.toFunctor
local notation "R" => MonoidalRightAction.actionRight
local notation "A" => obj C F.toFunctor
local notation "V" => ev C F.toFunctor


section
variable (P : M ⥤ N) [P.Additive] [P.Linear ℂ]

instance : (functor C P).Additive where
  map_add {m n} f g := by
    apply ext C P
    intro X
    rw [map_ev]
    change ev C P m X ≫ P.map ((actionLeft M X).map (f + g)) =
      (actionLeft N X).map (_ + _) ≫ _
    rw [Functor.map_add,Functor.map_add,Functor.map_add,Preadditive.add_comp,Preadditive.comp_add]
    exact congrArg₂ (· + ·) (map_ev C P f X).symm (map_ev C P g X).symm

instance : (functor C P).Linear ℂ where
  map_smul {m n} f a := by
    apply ext C P
    intro X
    rw [map_ev]
    change ev C P m X ≫ P.map ((actionLeft M X).map (a • f)) =
      (actionLeft N X).map (a • _) ≫ _
    rw [Functor.map_smul,Functor.map_smul,Functor.map_smul,Linear.smul_comp,Linear.comp_smul]
    exact congrArg (a • ·) (map_ev C P f X).symm
end

/-- Coinduce on the left, retaining equivariance on the right. -/
def biCoind : BimoduleFunctor C D M N := by
  let := rightLax C D F
  refine { toModuleFunctor := coind C U
           rightLinear := ModuleLineator.strong (C := Dᴹᵒᵖ) (functor C U)
           interchange := ?_ }
  intro X m Y
  apply ext C U
  intro T
  change T ⊴ₗ (μₗ (R N Y) X (A m) ≫ left C U X m ⊵ᵣ Y ≫ right C D F Y (X ⊙ₗ m)) ≫
      V ((X ⊙ₗ m) ⊙ᵣ Y) T =
    T ⊴ₗ (X ⊴ₗ right C D F Y m ≫ left C U X (m ⊙ᵣ Y) ≫ map C U (μₗ (R M Y) X m)) ≫ V ((X ⊙ₗ m) ⊙ᵣ Y) T
  simp only [actionHomRight_comp,Category.assoc,right_ev]
  erw [map_ev' C U (μₗ (R M Y) X m),left_ev_assoc C U X (m ⊙ᵣ Y) T,nested_assoc,
    right_ev_assoc C D F Y m (T ⊗ X)]
  erw [μₗ_naturality_right_assoc (R N Y) T (left C U X m),
    ← MonoidalRightAction.comp_actionHomLeft_assoc (T ⊴ₗ left C U X m) (V (X ⊙ₗ m) T)]
  rw [left_ev]
  simp only [MonoidalRightAction.comp_actionHomLeft,Category.assoc]
  erw [μₗ_associativity_inv_assoc (R N Y) T X (A m),
    μₗ_naturality_right_assoc U (mop Y) (αₗ T X m).hom]
  erw [← (U).map_comp,← (U).map_comp,← (U).map_comp,
    δₗ_associativity_assoc (R M Y) T X m, ← actionHomRight_comp,δₗ_comp_μₗ,actionHomRight_id,
    Category.comp_id]
  rfl

def biCounit : (biCoind C D F).asRight ⟶ F where
  hom := counit C U
  comm := by
    intro Y m
    change right C D F Y.unmop m ≫ (λₗ[C] (A (m ⊙ᵣ Y.unmop))).inv ≫
      V (m ⊙ᵣ Y.unmop) (𝟙_ C) ≫ (U).map (λₗ[C] _).hom =
        ((λₗ[C] (A m)).inv ≫ V m (𝟙_ C) ≫ (U).map (λₗ[C] m).hom) ⊵ᵣ Y.unmop ≫
          μₗ U Y m
    rw [← actionUnitIso_inv_naturality_assoc,right_ev_assoc,← (U).map_comp]
    erw [μₗ_unitality_inv_assoc (R N Y.unmop) (A m), δₗ_unitality_hom (R M Y.unmop) m]
    simp only [MonoidalRightAction.comp_actionHomLeft,Category.assoc]
    erw [μₗ_naturality_right U Y (λₗ[C] m).hom]
    rfl

variable (G : BimoduleFunctor C D M N)

def biPromote (t : G.asRight ⟶ F) : G ⟶ biCoind C D F where
  hom := (promote C U G.toModuleFunctor t.hom).hom
  left := (promote C U G.toModuleFunctor t.hom).comm
  right := by
    intro Y m
    apply ext C U
    intro X
    change X ⊴ₗ (μₗ G.toFunctor Y m ≫ promoteApp C U G.toModuleFunctor t.hom (m ⊙ᵣ Y.unmop)) ≫
        V (m ⊙ᵣ Y.unmop) X =
      X ⊴ₗ (promoteApp C U G.toModuleFunctor t.hom m ⊵ᵣ Y.unmop ≫ right C D F Y.unmop m) ≫ V (m ⊙ᵣ Y.unmop) X
    rw [actionHomRight_comp,Category.assoc,promote_ev,actionHomRight_comp,Category.assoc,right_ev]
    erw [μₗ_naturality_right_assoc (R N Y.unmop) X (promoteApp C U G.toModuleFunctor t.hom m),
      ← MonoidalRightAction.comp_actionHomLeft_assoc
        (X ⊴ₗ promoteApp C U G.toModuleFunctor t.hom m) (V m X)]
    rw [promote_ev,MonoidalRightAction.comp_actionHomLeft,Category.assoc]
    erw [← reassoc_of% (t.comm Y (X ⊙ₗ m)),reassoc_of% (G.interchange X m Y.unmop),
      ← t.hom.naturality, ← G.toFunctor.map_comp_assoc,μₗ_comp_δₗ,G.toFunctor.map_id,Category.id_comp]
    rfl


variable [∀ Y : D, (R N Y).Additive] [∀ Y : D, (R N Y).Linear ℂ]

local instance rightAdditive (Y : Dᴹᵒᵖ) : (actionLeft N Y).Additive :=
  inferInstanceAs (R N Y.unmop).Additive

local instance rightLinearAction (Y : Dᴹᵒᵖ) : (actionLeft N Y).Linear ℂ :=
  inferInstanceAs ((R N Y.unmop).Linear ℂ)

/-- The right adjunction for the functor forgetting the left action. -/
def biHomEquiv : (G ⟶ biCoind C D F) ≃ₗ[ℂ] (G.asRight ⟶ F) where
  toFun t := t.asRight ≫ biCounit C D F
  invFun := biPromote C D F G
  left_inv t := BimoduleFunctor.Hom.ext
    (congrArg (fun u => u.hom) ((homEquiv C U G.toModuleFunctor).left_inv t.asLeft))
  right_inv t := ModuleFunctor.Hom.ext ((homEquiv C U G.toModuleFunctor).right_inv t.hom)
  map_add' t s := Preadditive.add_comp _ _ _ t.asRight s.asRight _
  map_smul' a t := Linear.smul_comp _ _ _ a t.asRight _

end CatLib.ModuleCoinduction
