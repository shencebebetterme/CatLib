/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:53:12 +08:00
-/
module

public import CatLib.TensorCategory.Center.Schauenburg.Unit
public import CatLib.TensorCategory.Deequivariantization.CentralTensor
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift

/-! # Comparing the two models for relative tensor products

The full subcategory of bimodules with induced left action and the
Eilenberg–Moore construction give the same monoidal category up to a
tensor equivalence which is the identity on modules and morphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.Schauenburg
open CategoryTheory Category MonoidalCategory Limits Functor.LaxMonoidal
open CentralStrength MonoidalEM
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [MonoidalCategory C]
  (M : C) [MonObj M] [CentralMonObj M] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

omit [HasCoequalizers C] in
theorem tensorExact : Polyad.TensorExact C where
  left _ := ⟨fun _ _ => by infer_instance⟩
  right _ := ⟨fun _ _ => by infer_instance⟩

attribute [local instance] tensorExact monoidalMonad invertible canonical exact_monad
  CentralMonObj.monoidal CentralMonObj.forgetLaxMonoidal

/-- Same right modules with the tensor product constructed in the category
of algebras of the right-module monad. -/
def MonadModel (A : C) [MonObj A] := RightModules A

instance : Category (MonadModel M) := inferInstanceAs (Category (RightModules M))
instance : MonoidalCategory (MonadModel M) := MonoidalEM.monoidal (rightModuleMonad M)

def model : RightModules M ≌ MonadModel M := CategoryTheory.Equivalence.refl

def forgetModel : MonadModel M ⥤ C := (rightModuleMonad M).forget

instance : (forgetModel M).Faithful :=
  inferInstanceAs (rightModuleMonad M).forget.Faithful

instance : (forgetModel M).LaxMonoidal := MonoidalEM.forget (rightModuleMonad M)

local notation "T" => rightModuleMonad M
local notation "D" => CategoryTheory.Equivalence.functor (model M)
local notation "V" => forgetModel M

def modelUnit : 𝟙_ (MonadModel M) ≅ (D).obj (𝟙_ _) :=
  (Monad.Algebra.isoMk (A := 𝟙_ (RightModules M)) (B := (T).free.obj (𝟙_ C))
    (λ_ M).symm (regular_action M)).symm

variable (X Y : RightModules M)
local notation "p" => CentralMonObj.tensorQuotient X Y

theorem model_balance :
    X.a ▷ Y.A ≫ (p) =
      ((α_ X.A M Y.A).hom ≫ X.A ◁ CentralMonObj.leftAction Y.action) ≫ (p) := by
  rw [assoc]
  exact CentralMonObj.tensorQuotient_balanced X Y

def modelMap : MonoidalEM.prod X Y ⟶ X ⊗ Y where
  f := (relative M X Y).desc (p) (model_balance M X Y)
  h := by
    let f := (relative M X Y).desc (p) (model_balance M X Y)
    have e : q X Y ≫ f = (p) := (relative M X Y).fac _ _
    change f ▷ M ≫ (X ⊗ Y).a = (MonoidalEM.prod X Y).a ≫ f
    apply (cancel_epi (q X Y ▷ M)).mp
    rw [← comp_whiskerRight_assoc, e, CentralLocal.quotient_action_assoc, e]
    exact CentralMonObj.tensorQuotient_action X Y

theorem model_fac :
    q X Y ≫ (modelMap M X Y).f = (p) :=
  (relative M X Y).fac _ _

theorem model_iso : IsIso (modelMap M X Y) := by
  have h := relative M X Y
  let := h.pair
  have : IsIso ((T).forget.map (modelMap M X Y)) :=
    h.iso (ReflexiveQuotient.chosen (X.a ▷ Y.A)
      ((α_ X.A M Y.A).hom ≫ X.A ◁ CentralMonObj.leftAction Y.action)) (𝟙 _) (𝟙 _) _
      (by rw [id_comp, comp_id]) (by rw [id_comp, comp_id])
      (by rw [id_comp]; exact model_fac M X Y)
  exact isIso_of_reflects_iso _ (T).forget

local instance (A B : MonadModel M) : Epi (μ (V) A B) :=
  (relative M A B).epi

local instance (A B N : MonadModel M) : Epi (μ (V) A B ▷ (V).obj N) :=
  MonoidalEM.whisker_epi («T» := (T)) A B ((V).obj N)

theorem model_unit_fac :
    ε (V) ≫ (V).map (modelUnit M).hom = ε (T).forget := by
  change (T).η.app (𝟙_ C) ≫ (λ_ M).hom = MonObj.one (X := M) ≫ (𝟙 M ≫ 𝟙 M)
  rw [← regular_unit, assoc, Iso.inv_hom_id, id_comp]

@[instance_reducible] def modelLax : (D).LaxMonoidal := by
  let : ((D) ⋙ (V)).LaxMonoidal := inferInstanceAs (T).forget.LaxMonoidal
  refine laxMonoidalOfComposite (D) (V) (modelUnit M).hom (fun A B => modelMap M A B)
    (model_unit_fac M) ?_
  intro A B
  change q A B ≫ (modelMap M A B).f = μ (T).forget A B
  rw [CentralMonObj.forget_tensorator, model_fac]

/-- Identity on underlying modules. The tensor comparison is determined by
`q ≫ μ = p`, where `p` is the coequalizer used for the induced bimodules. -/
@[instance_reducible, local instance] def modelMonoidal : (D).Monoidal := by
  let := modelLax M
  let : IsIso (ε (D)) := (modelUnit M).isIso_hom
  let : ∀ A B, IsIso (μ (D) A B) := fun A B => model_iso M A B
  exact Functor.Monoidal.ofLaxMonoidal (D)

theorem model_tensor :
    μ (V) ((D).obj X) ((D).obj Y) ≫ (V).map (μ (D) X Y) =
      CentralMonObj.tensorQuotient X Y :=
  model_fac M X Y

end CatLib.Schauenburg
