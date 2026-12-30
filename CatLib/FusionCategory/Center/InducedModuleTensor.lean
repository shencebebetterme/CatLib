/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 08:40:10 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.UnitComparison
public import CatLib.FusionCategory.Center.CanonicalAlgebra
public import CatLib.TensorCategory.Condensation.FreeTensor
public import CatLib.TensorCategory.Condensation.ReverseTensor
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift

/-! # The canonical induced modules and the negative relative tensor product

For the central forgetful adjunction `U ⊣ I`, the action of `I(𝟙)` on
`I(V)` transposes the two counits followed by the right unitor of `V`.
Using the inverse crossing gives the corresponding left action. These
formulas descend the adjoint tensorator to the balanced product.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Functor.LaxMonoidal
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] {I : C ⥤ Center C}
  (a : Center.forget C ⊣ I)
local notation "H" => TensorFunctor.unitInternalHom a
local notation "L" => TensorFunctor.inducedUnitAlgebra a

/-- The right action on `I(V)` transposes `(ε_V ⊗ ε_𝟙)` followed by the right unitor. -/
@[reassoc] theorem inducedAction_counit (V : C) :
    (ModuleInternalHom.composition ((H) V) ((H) (𝟙_ C)) ((H) V)).f ≫ a.counit.app V =
      (a.counit.app V ⊗ₘ a.counit.app (𝟙_ C)) ≫ (ρ_ V).hom :=
  (TensorFunctor.act_counit a V).trans (Category.id_comp _)

/-- Evaluation after the negative left action is `λ_V ∘ (ε_𝟙 ⊗ ε_V)`. -/
@[reassoc] theorem inducedLeftAction_counit (V : C) :
    ((β_ (I.obj V) (L).X).inv ≫ ModuleInternalHom.composition ((H) V) ((H) (𝟙_ C)) ((H) V)).f ≫
        a.counit.app V = (a.counit.app (𝟙_ C) ⊗ₘ a.counit.app V) ≫ (λ_ V).hom := by
  let Z := I.obj V
  let A := I.obj (𝟙_ C)
  let b := (Center.forget C).mapIso (β_ Z A)
  change (b.inv ≫ _) ≫ _ = _
  rw [Category.assoc, inducedAction_counit]
  apply (cancel_epi b.hom).mp
  rw [Iso.hom_inv_id_assoc]
  change _ = (Z.2.β A.1).hom ≫ _
  rw [tensorHom_def' (a.counit.app V), tensorHom_def (a.counit.app (𝟙_ C))]
  simp only [Category.assoc]
  erw [← Z.2.naturality_assoc (a.counit.app (𝟙_ C)), HalfBraiding.β_unit_hom]
  monoidal

/-- The algebra `I(𝟙)` is also commutative for the inverse crossing. -/
theorem inducedUnit_commutative_reverse : letI := reverseBraiding (Center C); IsCommMonObj (L).X :=
  RightModules.commutative_reverse (L).X

variable [RightRigidCategory (Center C)]
local notation "J" => ModuleInternalHom.comparison (TensorFunctor.unitInternalHom a)

/-- The comparison on morphisms is exactly the induced central morphism `I(f)`. -/
theorem inducedModule_map {V W : C} (f : V ⟶ W) : ((J).map f).f = I.map f :=
  TensorFunctor.comparison_map a f

/-- Central induction as a functor into modules, with underlying maps `I(f)`. -/
def inducedModules : C ⥤ RightModules (L).X :=
  TensorFunctor.modules a

/-- The adjunction and internal-Hom comparisons agree on the canonical right modules. -/
def inducedModulesIso : inducedModules a ≅ (J) :=
  TensorFunctor.modulesIso a

local notation "K" => inducedModules a
/-- The adjoint comparison `I(X) ⊗ I(Y) → I(X ⊗ Y)` before descent. -/
abbrev inductionTensorator (X Y : C) : I.obj X ⊗ I.obj Y ⟶ I.obj (X ⊗ Y) :=
  TensorFunctor.productMap a X Y

omit [RightRigidCategory (Center C)] in
/-- The carrier of the induction tensorator transposes `ε_X ⊗ ε_Y`. -/
@[reassoc] theorem inductionTensorator_counit (X Y : C) :
    (inductionTensorator a X Y).f ≫ a.counit.app (X ⊗ Y) = a.counit.app X ⊗ₘ a.counit.app Y :=
  (TensorFunctor.productMap_counit a X Y).trans (Category.id_comp _)

/-- The dual action on the canonical right modules is provided by the negative crossing. -/
theorem inductionTensorator_balanced (X Y : C) :
    ((K).obj X).a ▷ I.obj Y ≫ inductionTensorator a X Y = (α_ _ _ _).hom ≫ I.obj X ◁
      ((β_ (I.obj Y) (L).X).inv ≫ ((K).obj Y).a) ≫ inductionTensorator a X Y := by
  refine TensorFunctor.balanced_of_left_action a X Y _ ?_
  apply TensorFunctor.left_action_of_counit
  rw [show ((K).obj Y).a = _ from ModuleInternalHom.comparison_action (H) Y]
  exact (inducedLeftAction_counit a Y).trans (Category.id_comp _).symm

/-- The adjoint tensorator commutes with the right action on the second input. -/
theorem inductionTensorator_action (X Y : C) :
    inductionTensorator a X Y ▷ (L).X ≫ ((K).obj (X ⊗ Y)).a =
      (α_ _ _ _).hom ≫ I.obj X ◁ ((K).obj Y).a ≫ inductionTensorator a X Y :=
  TensorFunctor.productMap_action a X Y

omit [RightRigidCategory (Center C)] in
/-- The unit `𝟙 → I(𝟙)` of the internal End algebra transposes the identity. -/
theorem inducedUnit_one_counit : (MonObj.one (X := (L).X)).f ≫ a.counit.app (𝟙_ C) = 𝟙 _ :=
  TensorFunctor.one_counit a

section Negative
variable [HasCoequalizers (Center C)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

local instance : BraidedCategory (Center C) := reverseBraiding (Center C)
local instance : IsCommMonObj (L).X := inducedUnit_commutative_reverse a

/-- The balanced map `I(X) ⊗_{I(𝟙)} I(Y) → I(X ⊗ Y)` is linear for the negative product. -/
def inducedModulesTensorator (X Y : C) : (K).obj X ⊗ (K).obj Y ⟶ (K).obj (X ⊗ Y) := by
  let P := (K).obj X
  let Q := (K).obj Y
  let q := RightModules.tensorQuotient P Q
  let m := RightModules.tensorDesc P Q (inductionTensorator a X Y) (inductionTensorator_balanced a X Y)
  have fac : q ≫ m = inductionTensorator a X Y := RightModules.tensorQuotient_desc _ _ _ (inductionTensorator_balanced a X Y)
  refine ⟨m, ?_⟩
  apply (cancel_epi (q ▷ (L).X)).mp
  change _ ≫ m ▷ (L).X ≫ ((K).obj _).a = _ ≫ (P ⊗ Q).a ≫ m
  rw [← comp_whiskerRight_assoc, fac, inductionTensorator_action]
  erw [RightModules.tensorQuotient_action_assoc P Q, fac]
  rfl

@[reassoc] theorem quotient_inducedModulesTensorator (X Y : C) :
    RightModules.tensorQuotient ((K).obj X) ((K).obj Y) ≫ (inducedModulesTensorator a X Y).f =
      inductionTensorator a X Y := RightModules.tensorQuotient_desc _ _ _ (inductionTensorator_balanced a X Y)

local notation "U" => Monad.forget (rightModuleMonad (Mon.X (TensorFunctor.inducedUnitAlgebra a)))

/-- Coherence for central induction descends along the epimorphic balanced quotients. -/
@[instance_reducible] def inducedModulesLaxMonoidal : (K).LaxMonoidal := by
  letI : ((K) ⋙ U).LaxMonoidal := a.rightAdjointLaxMonoidal
  letI (P Q : RightModules (L).X) : Epi (μ (U) P Q) := by rw [RightModules.forget_tensorator]; infer_instance
  letI (P Q R : RightModules (L).X) : Epi (μ (U) P Q ▷ (U).obj R) := by
    rw [RightModules.forget_tensorator]; infer_instance
  apply laxMonoidalOfComposite (K) (U) (ModuleInternalHom.comparisonGeneratorIso (H)).inv (inducedModulesTensorator a)
  · apply (a.homEquiv _ _).symm.injective
    change ((MonObj.one (X := (L).X) ≫ (𝟙 _ ≫ 𝟙 _)) ≫ 𝟙 _).f ≫ a.counit.app _ =
      (a.homEquiv (𝟙_ (Center C)) (𝟙_ C)).symm ((a.homEquiv (𝟙_ (Center C)) (𝟙_ C)) (𝟙 _))
    simp only [Category.comp_id, Equiv.symm_apply_apply]
    exact inducedUnit_one_counit a
  · intro X Y
    rw [RightModules.forget_tensorator]
    exact quotient_inducedModulesTensorator a X Y

end Negative
end CatLib.FusionCenter
