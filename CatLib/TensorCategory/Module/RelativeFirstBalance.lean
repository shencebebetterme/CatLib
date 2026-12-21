/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 09:39:04 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeMixedSlice
public import CatLib.TensorCategory.Module.PrecompositionAction
public import CatLib.TensorCategory.Module.RestrictionMonoidal

/-! # Balancing as a transformation of module functors -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C B : Type*} [Category* C] [Category* B]
    [MonoidalCategory C] [MonoidalCategory B]
    {M N P : Type u} [Category.{v} M] [Category.{v} N] [Category.{v} P]
    [Abelian M] [Abelian N] [Abelian P] [Linear k M] [Linear k N] [Linear k P]
    [MonoidalRightAction C M] [MonoidalLeftAction C N]
    (T : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M) (N := N) (P := P) k)
    (F : B ⥤ DualModuleCategory Cᴹᵒᵖ M k) [F.Monoidal]
local notation "J" => T.tensor.obj.toFunctor
local notation "H" => RightExactModuleFunctor C N N k
local notation "G" => RightExactModuleFunctor Cᴹᵒᵖ M M k
local notation "S" => T.firstEnd
open Functor.LaxMonoidal Functor.OplaxMonoidal

open Functor.OplaxLeftLinear DualModuleCategory
local notation "D" => T.tensor.obj.balance
local notation "U" => RightExactModuleFunctor B M P k

/-- Regard the universal balanced functor as a family of right exact
module functors on the first variable. -/
def balancedFamily :
    letI := RestrictAction.action F M
    letI := T.firstAction F
    N ⥤ U := by
  let := RestrictAction.action F M
  let := T.firstAction F
  exact (rightExactModuleFunctor B M P k).lift (T.firstFamily F) T.tensor.property.1

theorem first_balance (X : G) (m : M) (x : C) (n : N) :
    ((S).obj X).map ((D) m x n).hom ≫ (T.firstIso X m (x ⊙ₗ n)).hom =
      (T.firstIso X (m ⊙ᵣ x) n).hom ≫
      (J).map (δₗ X.obj.toFunctor (mop x) m ×ₘ 𝟙 n) ≫
      ((D) (X.obj.toFunctor.obj m) x n).hom := by
  have e := (T.mapModuleFunctorsIso T X (𝟙_ (H))).hom.comm m x n
  rw [mapExterior_balance] at e
  change _ = _ ≫ _ ≫ _ ≫ (J).map (𝟙 _) at e
  rw [CategoryTheory.Functor.map_id,Category.comp_id] at e
  exact e

variable [RigidCategory C] [∀ X : Cᴹᵒᵖ, (actionLeft M X).Linear k]

/-- The restriction of the double dual action, in precomposition order. -/
def translations :
    letI := RestrictAction.action F M
    C ⥤ (DualModuleCategory B M k)ᴹᵒᵖ := by
  let := RestrictAction.action F M
  exact (unreversedFunctor (doubleDualAction k Cᴹᵒᵖ M) ⋙
    RestrictAction.restrictionExact F M M k) ⋙
    (mopMopEquivalence (RightExactModuleFunctor B M M k)).inverse

instance translations_monoidal : (translations F).Monoidal := by
  let := RestrictAction.action F M
  unfold translations
  infer_instance

/-- Each balancing isomorphism is B-equivariant. -/
def familyBalance (x : C) (n : N) :
    letI := RestrictAction.action F M
    letI := T.firstAction F
    (translations F).obj x ⊙ₗ (T.balancedFamily F).obj n ≅
      (T.balancedFamily F).obj (x ⊙ₗ n) := by
  let := RestrictAction.action F M
  let := T.firstAction F
  let L := (translations F).obj x ⊙ₗ (T.balancedFamily F).obj n
  let R := (T.balancedFamily F).obj (x ⊙ₗ n)
  let e : L.obj.toFunctor ≅ R.obj.toFunctor :=
    NatIso.ofComponents (fun m => (D) m x n) (by
      intro m m' f
      change (J).map ((f ⊵ᵣ x) ×ₘ 𝟙 n) ≫ _ = _ ≫ (J).map (f ×ₘ 𝟙 _)
      simpa using T.tensor.obj.naturality f (𝟙 x) (𝟙 n))
  have h : IsModuleNatTrans B e.hom := by
    intro X m
    exact (Category.assoc _ _ _).trans (T.first_balance (F.obj X).unmop m x n).symm
  exact ObjectProperty.isoMk _ (ModuleFunctor.isoMk e h (h.inv e))

/-- Moving a right translation across the product makes the whole
family C-linear for precomposition by the restricted translations. -/
@[instance_reducible] def balancedLinear :
    letI := RestrictAction.action F M
    letI := T.firstAction F
    letI := RestrictAction.action (translations F) (U)
    (T.balancedFamily F).LeftLinear C := by
  let := RestrictAction.action F M
  let := T.firstAction F
  let := RestrictAction.action (translations F) (U)
  let L := T.balancedFamily F
  let : L.LaxLeftLinear C := {
    μₗ := fun x n => (T.familyBalance F x n).hom
    μₗ_naturality_left := fun {x y} f n => by
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change (J).map ((m ⊴ᵣ f) ×ₘ 𝟙 n) ≫ ((D) m y n).hom =
        ((D) m x n).hom ≫ (J).map (𝟙 m ×ₘ (f ⊵ₗ n))
      simpa using T.tensor.obj.naturality (𝟙 m) f (𝟙 n)
    μₗ_naturality_right := fun x {n n'} f => by
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change (J).map (𝟙 (m ⊙ᵣ x) ×ₘ f) ≫ ((D) m x n').hom =
        ((D) m x n).hom ≫ (J).map (𝟙 m ×ₘ (x ⊴ₗ f))
      simpa using T.tensor.obj.naturality (𝟙 m) (𝟙 x) f
    μₗ_unitality := fun n => by
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change (J).map ((((ρᵣ[C] m).hom ≫ 𝟙 _) ≫ 𝟙 _) ×ₘ 𝟙 n) ≫ 𝟙 _ = _
      rw [Category.comp_id,Category.comp_id,Category.comp_id]
      exact (T.tensor.obj.unit m n).symm
    μₗ_associativity := fun x y n => by
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change _ = ((J).map ((((αᵣ m x y).hom ≫ 𝟙 _) ≫ 𝟙 _) ×ₘ 𝟙 n) ≫ 𝟙 _) ≫
        ((D) (m ⊙ᵣ x) y n).hom ≫ ((D) m x (y ⊙ₗ n)).hom
      rw [Category.comp_id,Category.comp_id,Category.comp_id]
      exact (T.tensor.obj.associativity m x y n).symm }
  let (x : C) (n : N) : IsIso (μₗ L x n) :=
    inferInstanceAs (IsIso (T.familyBalance F x n).hom)
  exact ModuleInternalHom.leftLinearOfIsIso L

end CatLib.RelativeDeligneTensorProduct
