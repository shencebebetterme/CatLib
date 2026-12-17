/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 23:25:07 +08:00
-/
module

public import CatLib.TensorCategory.Module.MatrixAlgebra
public import CatLib.TensorCategory.Module.LeftActionFunctor
public import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Left modules over an internal matrix algebra (EGNO 7.10.2)

Generation by X makes X ⊗ (−) faithful. Its adjunction with Xᘁ ⊗ (−)
has monad given by the left action of the same internal endomorphism
algebra that occurs in the right module construction.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleInternalHom
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] (X : C)

/-- An epimorphism onto the unit from a translate of X suffices for
left tensoring by X to detect equality of morphisms. -/
theorem faithfulTensorLeftOfGenerator [RightRigidCategory C]
    (gen : ∀ Y : C, ∃ (Z : C) (f : Z ⊗ X ⟶ Y), Epi f) : (tensorLeft X).Faithful where
  map_injective {Y W} f g h := by
    obtain ⟨Z, p, hp⟩ := gen (𝟙_ C)
    let := (tensorRightAdjunction Y (Yᘁ)).isLeftAdjoint
    have : Epi (p ▷ Y) := (tensorRight Y).map_epi p
    apply (cancel_epi (p ▷ Y ≫ (λ_ Y).hom)).mp
    change X ◁ f = X ◁ g at h
    rw [Category.assoc, Category.assoc, ← leftUnitor_naturality, ← leftUnitor_naturality,
      ← whisker_exchange_assoc, ← whisker_exchange_assoc]
    have w : (Z ⊗ X) ◁ f = (Z ⊗ X) ◁ g := by
      apply (cancel_mono (α_ Z X W).hom).mp
      rw [associator_naturality_right, associator_naturality_right, h]
    rw [w]

variable [RightRigidCategory C]
local notation "D" => (Xᘁ : C)
local notation "A" => (X ⊗ D)
local notation "e" => regular X X

theorem matrixEval : (e).eval = (α_ X D X).hom ≫ X ◁ ε_ X D ≫ (ρ_ X).hom := by
  change (𝟙 A) ▷ X ≫ (𝟙 A) ▷ X ≫ (α_ X D X).hom ≫ X ◁ ε_ X D ≫ (ρ_ X).hom = _
  simp

theorem matrixUnit : identity (e) = η_ X D := by
  apply (e).homEquiv.injective
  have rhs : (e).homEquiv (η_ X D) = η_ X D ▷ X ≫ (e).eval := (e).homEquiv_eq _
  rw [rhs, matrixEval, ExactPairing.evaluation_coevaluation_assoc, Iso.inv_hom_id, Category.comp_id]
  exact (e).homEquiv.apply_symm_apply _

theorem matrixMul : composition (e) (e) (e) =
    (α_ A X D).inv ≫ (e).eval ▷ D := by
  apply (e).homEquiv.injective
  have rhs {T : C} (f : T ⟶ A) : (e).homEquiv f = f ▷ X ≫ (e).eval := (e).homEquiv_eq f
  have cmp : (e).homEquiv (composition (e) (e) (e)) =
      (α_ A A X).hom ≫ A ◁ (e).eval ≫ (e).eval := (e).homEquiv.apply_symm_apply _
  rw [cmp, rhs, matrixEval, comp_whiskerRight, Category.assoc,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
  monoidal

/-- The left action monad is the monad of Xᘁ ⊗ (−) ⊣ X ⊗ (−). -/
def matrixLeftMonadIso :
    leftActionMonad C (matrixAlgebra X).X ≅ (tensorLeftAdjunction X D).toMonad :=
  MonadIso.mk (NatIso.ofComponents (fun Y => α_ X D Y)
      (by intro U V f; exact associator_naturality_right X D f))
    (fun Y => by
      change ((λ_ Y).inv ≫ identity (e) ▷ Y) ≫ (α_ X D Y).hom =
        (λ_ Y).inv ≫ η_ X D ▷ Y ≫ (α_ X D Y).hom ≫ X ◁ 𝟙 _
      rw [matrixUnit, whiskerLeft_id, Category.comp_id, Category.assoc])
    (fun Y => by
      change ((α_ A A Y).inv ≫ composition (e) (e) (e) ▷ Y) ≫ (α_ X D Y).hom =
        (A ◁ (α_ X D Y).hom ≫ (α_ X D (X ⊗ (D ⊗ Y))).hom) ≫
        X ◁ (D ◁ 𝟙 _ ≫ (α_ D X (D ⊗ Y)).inv ≫ ε_ X D ▷ (D ⊗ Y) ≫ (λ_ (D ⊗ Y)).hom)
      rw [matrixMul, matrixEval, whiskerLeft_id, Category.id_comp]
      monoidal)

/-- The comparison functor for the left matrix algebra action. -/
def matrixLeftComparison : C ⥤ LeftActionModules C (matrixAlgebra X).X :=
  Monad.comparison (tensorLeftAdjunction X D) ⋙
    (Monad.algebraEquivOfIsoMonads (matrixLeftMonadIso X).symm).functor

/-- The matrix action on X ⊗ Y evaluates Xᘁ against X and leaves Y unchanged. -/
theorem matrixLeftComparison_action (Y : C) : ((matrixLeftComparison X).obj Y).a =
    (α_ A X Y).inv ≫ (e).eval ▷ Y := by
  change (α_ X D (X ⊗ Y)).hom ≫ X ◁
    (D ◁ 𝟙 _ ≫ (α_ D X Y).inv ≫ ε_ X D ▷ Y ≫ (λ_ Y).hom) = _
  rw [matrixEval, whiskerLeft_id, Category.id_comp]
  monoidal

open MonoidalOpposite MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalRightAction MonoidalLeftAction
attribute [local instance] LeftActionModules.rightAction MonoidalLeftAction.monoidalOppositeLeftAction
local notation "F" => matrixLeftComparison X

/-- The associator is a left-module isomorphism on the free tensor factor. -/
def matrixLeftLineator (Z : Cᴹᵒᵖ) (Y : C) :
    Z ⊙ₗ (F).obj Y ≅ (F).obj (Z ⊙ₗ Y) :=
  Monad.Algebra.isoMk (by exact α_ X Y Z.unmop) (by
    change A ◁ (α_ X Y Z.unmop).hom ≫ ((F).obj (Y ⊗ Z.unmop)).a =
      ((α_ A (X ⊗ Y) Z.unmop).inv ≫ ((F).obj Y).a ▷ Z.unmop) ≫ (α_ X Y Z.unmop).hom
    rw [matrixLeftComparison_action, matrixLeftComparison_action]
    monoidal)

/-- The matrix comparison intertwines the right C-actions. -/
@[instance_reducible] def matrixLeftLinear : (F).LeftLinear Cᴹᵒᵖ := by
  letI : (F).LaxLeftLinear Cᴹᵒᵖ := {
    μₗ Z Y := (matrixLeftLineator X Z Y).hom
    μₗ_naturality_left := by
      intro Z W f Y
      apply Monad.Algebra.Hom.ext
      change (X ⊗ Y) ◁ f.unmop ≫ (α_ X Y W.unmop).hom =
        (α_ X Y Z.unmop).hom ≫ X ◁ (Y ◁ f.unmop)
      exact associator_naturality_right _ _ _
    μₗ_naturality_right := by
      intro Z Y W f
      apply Monad.Algebra.Hom.ext
      change (X ◁ f) ▷ Z.unmop ≫ (α_ X W Z.unmop).hom =
        (α_ X Y Z.unmop).hom ≫ X ◁ (f ▷ Z.unmop)
      exact associator_naturality_middle _ _ _
    μₗ_associativity := by
      intro Z W Y
      apply Monad.Algebra.Hom.ext
      change (α_ X Y (W.unmop ⊗ Z.unmop)).hom ≫ X ◁ (α_ Y W.unmop Z.unmop).inv =
        ((α_ (X ⊗ Y) W.unmop Z.unmop).inv ≫ 𝟙 _) ≫
        (α_ X Y W.unmop).hom ▷ Z.unmop ≫ (α_ X (Y ⊗ W.unmop) Z.unmop).hom
      monoidal
    μₗ_unitality := by
      intro Y
      apply Monad.Algebra.Hom.ext
      change (ρ_ (X ⊗ Y)).hom ≫ 𝟙 _ = (α_ X Y (𝟙_ C)).hom ≫ X ◁ (ρ_ Y).hom
      monoidal }
  letI (Z : Cᴹᵒᵖ) (Y : C) : IsIso (μₗ F Z Y) := (matrixLeftLineator X Z Y).isIso_hom
  exact leftLinearOfIsIso F

variable [LeftRigidCategory C] [Abelian C]
  (gen : ∀ Y : C, ∃ (Z : C) (f : Z ⊗ X ⟶ Y), Epi f)

/-- EGNO 7.10.2. For a generator X of the left regular module category,
Y ↦ X ⊗ Y is an equivalence with left modules over X ⊗ Xᘁ, compatible
with the right C-actions, viewed here as left actions of the reverse category. -/
def matrixLeftModuleEquivalence :
    ModuleEquivalence Cᴹᵒᵖ C (LeftActionModules C (matrixAlgebra X).X) := by
  letI := faithfulTensorLeftOfGenerator X gen
  letI : (tensorLeft X).ReflectsIsomorphisms := ⟨fun f _ => by
    have : Mono f := (tensorLeft X).mono_of_mono_map inferInstance
    have : Epi f := (tensorLeft X).epi_of_epi_map inferInstance
    exact isIso_of_mono_of_epi f⟩
  letI := (tensorLeftAdjunction (ᘁX : C) X).isLeftAdjoint
  letI : Monad.PreservesColimitOfIsReflexivePair (tensorLeft X) := ⟨fun _ _ => inferInstance⟩
  letI := (Monad.monadicOfHasPreservesReflexiveCoequalizersOfReflectsIsomorphisms
    (tensorLeftAdjunction X D)).eqv
  exact { toFunctor := F
          linear := matrixLeftLinear X
          isEquivalence := inferInstanceAs (Monad.comparison (tensorLeftAdjunction X D) ⋙
            (Monad.algebraEquivOfIsoMonads (matrixLeftMonadIso X).symm).functor).IsEquivalence }

theorem matrixLeftModuleEquivalence_obj (Y : C) :
    ((matrixLeftModuleEquivalence X gen).toFunctor.obj Y).A = X ⊗ Y := rfl

/-- The underlying equivalence, usable without selecting opposite-action instances. -/
def matrixLeftEquivalence : C ≌ LeftActionModules C (matrixAlgebra X).X :=
  (matrixLeftModuleEquivalence X gen).toFunctor.asEquivalence

theorem matrixLeftEquivalence_obj (Y : C) :
    ((matrixLeftEquivalence X gen).functor.obj Y).A = X ⊗ Y := rfl

theorem matrixLeftEquivalence_map {Y Z : C} (f : Y ⟶ Z) :
    ((matrixLeftEquivalence X gen).functor.map f).f = X ◁ f := rfl

end CatLib.ModuleInternalHom
