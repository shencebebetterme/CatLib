/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:46:22 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.UnitComparison
public import CatLib.TensorCategory.Deequivariantization.CentralAlgebra
public import CatLib.TensorCategory.Deequivariantization.CentralFree
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift

/-! # The tensor comparison for the regular function algebra

The counit of `U ⊣ Ind` evaluates at the identity. The two actions of
`Ind(𝟙)` on `Ind(V)` both evaluate to the ordinary action of `𝟙` on `V`.
Consequently the adjoint tensorator descends along the balanced quotient
`Ind(X) ⊗ Ind(Y) ⟶ Ind(X) ⊗_{Ind(𝟙)} Ind(Y)`.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Functor.LaxMonoidal
open scoped MonoidalLeftAction CentralMonObj
set_option backward.isDefEq.respectTransparency false
attribute [local instance] forgetAction

variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]
  [MonoidalCategory C] [MonoidalGroupAction G C]

@[simp] theorem whiskerLeft_hom (Z : EquivariantObject G C) {X Y : EquivariantObject G C}
    (f : X ⟶ Y) : (Z ◁ f).hom = Z.obj ◁ f.hom := id_tensorHom _ _

@[simp] theorem whiskerRight_hom {X Y : EquivariantObject G C} (f : X ⟶ Y)
    (Z : EquivariantObject G C) : (f ▷ Z).hom = f.hom ▷ Z.obj := tensorHom_id _ _

variable (G C) [Finite G] [Abelian C] [RigidCategory C] [MonoidalPreadditive C]

local notation "I" => induction G C
local notation "E" => EquivariantObject G C
local notation "adj" => coinductionAdjunction G C
local notation "H" => TensorFunctor.unitInternalHom (adj)
local notation "L" => regularAlgebra G C
local notation "R" => regularCentral G C

/-- The central structure on the actual internal End `[𝟙,𝟙]` is the one
carried by the function algebra in the Drinfeld center. -/
scoped instance regularStructure : CentralMonObj (L).X where
  half := (R).2
  one X := (centralOne G C).comm X
  mul X := (centralMul G C).comm X
  comm := congrArg Center.Hom.f (IsCommMonObj.mul_comm (R))

/-- The half-braiding of `Ind(𝟙)` specializes at the identity to the unit crossing. -/
@[reassoc] theorem crossing_counit (Y : E) :
    (((R).2.β Y).hom).hom ≫ Y.obj ◁ (adj).counit.app (𝟙_ C) =
      (adj).counit.app (𝟙_ C) ▷ Y.obj ≫ (λ_ Y.obj).hom ≫ (ρ_ Y.obj).inv := by
  have h := crossing_regularEval C Y (1 : G)
  rw [regularEval, translate_one] at h
  rw [coinduction_counit]
  exact h

omit [RigidCategory C] [MonoidalPreadditive C] in
/-- The right action on `I(V)` transposes `(ε_V ⊗ ε_𝟙)` followed by the right unitor. -/
@[reassoc] theorem inducedAction_counit (V : C) :
    (ModuleInternalHom.composition ((H) V) ((H) (𝟙_ C)) ((H) V)).hom ≫ (adj).counit.app V =
      ((adj).counit.app V ⊗ₘ (adj).counit.app (𝟙_ C)) ≫ (ρ_ V).hom :=
  (TensorFunctor.act_counit (adj) V).trans (Category.id_comp _)

/-- The left action determined by the central structure evaluates to `λ_V`. -/
@[reassoc] theorem inducedLeftAction_counit (V : C) :
    (((R).2.β ((I).obj V)).hom ≫ ModuleInternalHom.composition ((H) V) ((H) (𝟙_ C)) ((H) V)).hom ≫
        (adj).counit.app V = ((adj).counit.app (𝟙_ C) ⊗ₘ (adj).counit.app V) ≫ (λ_ V).hom := by
  rw [comp_hom, Category.assoc, inducedAction_counit, tensorHom_def', Category.assoc]
  erw [crossing_counit_assoc G C ((I).obj V), MonoidalCategory.tensorHom_def]
  monoidal

local notation "J" => CategoryTheory.Equivalence.functor (recovery G C)

/-- The induction functor taking values in right `Ind(𝟙)`-modules. -/
def inducedModules : C ⥤ RightModules (L).X :=
  TensorFunctor.modules (adj)

/-- Induction and the internal-Hom comparison agree on the canonical right modules. -/
def inducedModulesIso : inducedModules G C ≅ (J) :=
  TensorFunctor.modulesIso (adj)

local notation "K" => inducedModules G C
/-- The adjoint comparison `I(X) ⊗ I(Y) → I(X ⊗ Y)` before descent. -/
abbrev inductionTensorator (X Y : C) : (I).obj X ⊗ (I).obj Y ⟶ (I).obj (X ⊗ Y) :=
  TensorFunctor.productMap (adj) X Y

omit [RigidCategory C] [MonoidalPreadditive C] in
/-- The carrier of the induction tensorator transposes `ε_X ⊗ ε_Y`. -/
@[reassoc] theorem inductionTensorator_counit (X Y : C) :
    (inductionTensorator G C X Y).hom ≫ (adj).counit.app (X ⊗ Y) = (adj).counit.app X ⊗ₘ (adj).counit.app Y :=
  (TensorFunctor.productMap_counit (adj) X Y).trans (Category.id_comp _)

omit [RigidCategory C] [MonoidalPreadditive C] [MonoidalGroupAction G C] [MonoidalCategory C] in
/-- Evaluation of an adjunct `Z ⟶ Ind(X)` is composition with the counit. -/
theorem coinduction_homEquiv_symm {Z : E} {X : C} (f : Z ⟶ (I).obj X) :
    ((adj).homEquiv Z X).symm f = f.hom ≫ (adj).counit.app X := rfl

/-- The adjoint tensorator is balanced for the two actions of the function algebra. -/
theorem inductionTensorator_balanced (X Y : C) :
    ((K).obj X).a ▷ (I).obj Y ≫ inductionTensorator G C X Y = (α_ _ _ _).hom ≫ (I).obj X ◁
      (((R).2.β ((I).obj Y)).hom ≫ ((K).obj Y).a) ≫ inductionTensorator G C X Y := by
  refine TensorFunctor.balanced_of_left_action (adj) X Y _ ?_
  apply TensorFunctor.left_action_of_counit
  rw [show ((K).obj Y).a = _ from ModuleInternalHom.comparison_action (H) Y]
  exact (inducedLeftAction_counit G C Y).trans (Category.id_comp _).symm

omit [MonoidalPreadditive C] in
/-- The adjoint tensorator commutes with the right action on the second input. -/
theorem inductionTensorator_action (X Y : C) :
    inductionTensorator G C X Y ▷ (L).X ≫ ((K).obj (X ⊗ Y)).a =
      (α_ _ _ _).hom ≫ (I).obj X ◁ ((K).obj Y).a ≫ inductionTensorator G C X Y :=
  TensorFunctor.productMap_action (adj) X Y

omit [RigidCategory C] [MonoidalPreadditive C] in
/-- The algebra unit evaluates at the identity to the identity of `𝟙`. -/
theorem inducedUnit_one_counit : (MonObj.one (X := (L).X)).hom ≫ (adj).counit.app (𝟙_ C) = 𝟙 _ :=
  TensorFunctor.one_counit (adj)

/-- The balanced map `I(X) ⊗_{I(𝟙)} I(Y) → I(X ⊗ Y)` is linear for the central product. -/
def inducedModulesTensorator (X Y : C) : (K).obj X ⊗ (K).obj Y ⟶ (K).obj (X ⊗ Y) := by
  let P := (K).obj X
  let Q := (K).obj Y
  let q := CentralMonObj.tensorQuotient P Q
  let m := CentralMonObj.tensorDesc P Q (inductionTensorator G C X Y) (inductionTensorator_balanced G C X Y)
  have fac : q ≫ m = inductionTensorator G C X Y := CentralMonObj.tensorQuotient_desc _ _ _ (inductionTensorator_balanced G C X Y)
  refine ⟨m, ?_⟩
  apply (cancel_epi (q ▷ (L).X)).mp
  change _ ≫ m ▷ (L).X ≫ ((K).obj _).a = _ ≫ (P ⊗ Q).a ≫ m
  rw [← comp_whiskerRight_assoc, fac, inductionTensorator_action]
  erw [CentralMonObj.tensorQuotient_action_assoc P Q, fac]
  rfl

@[reassoc] theorem quotient_inducedModulesTensorator (X Y : C) :
    CentralMonObj.tensorQuotient ((K).obj X) ((K).obj Y) ≫ (inducedModulesTensorator G C X Y).f =
      inductionTensorator G C X Y := CentralMonObj.tensorQuotient_desc _ _ _ (inductionTensorator_balanced G C X Y)

local notation "U" => Monad.forget (rightModuleMonad (Mon.X (TensorFunctor.inducedUnitAlgebra (adj))))

/-- Coherence for induction descends along the epimorphic balanced quotients. -/
@[instance_reducible] def inducedModulesLaxMonoidal : (K).LaxMonoidal := by
  letI : ((K) ⋙ U).LaxMonoidal := (adj).rightAdjointLaxMonoidal
  letI (P Q : RightModules (L).X) : Epi (μ (U) P Q) := by rw [CentralMonObj.forget_tensorator]; infer_instance
  letI (P Q W : RightModules (L).X) : Epi (μ (U) P Q ▷ (U).obj W) := by
    rw [CentralMonObj.forget_tensorator]; infer_instance
  apply laxMonoidalOfComposite (K) (U) (ModuleInternalHom.comparisonGeneratorIso (H)).inv (inducedModulesTensorator G C)
  · apply ((adj).homEquiv _ _).symm.injective
    change ((MonObj.one (X := (L).X) ≫ (𝟙 _ ≫ 𝟙 _)) ≫ 𝟙 _).hom ≫ (adj).counit.app _ =
      ((adj).homEquiv (𝟙_ (EquivariantObject G C)) (𝟙_ C)).symm (((adj).homEquiv (𝟙_ (EquivariantObject G C)) (𝟙_ C)) (𝟙 _))
    simp only [Category.comp_id, Equiv.symm_apply_apply]
    exact inducedUnit_one_counit G C
  · intro X Y
    rw [CentralMonObj.forget_tensorator]
    exact quotient_inducedModulesTensorator G C X Y

end CatLib.EquivariantObject
