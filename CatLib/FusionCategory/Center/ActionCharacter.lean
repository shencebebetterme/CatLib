/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 13:24:01 +08:00
-/
module

public import CatLib.FusionCategory.Center.ActionProjection
public import CatLib.FusionCategory.Center.AdjunctionMultiplicities
public import CatLib.FusionCategory.Center.Fusion
public import CatLib.FusionCategory.Center.InducedUnit
public import CatLib.TensorCategory.Module.DualCenterTensor
public import CatLib.TensorCategory.Module.GrothendieckAction

/-! # Characters of module actions from central multiplicities

The trace at P of an action on simples is the multiplicity of the
vacuum in the translation by the central induction of P.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.ActionProjection
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open DualModuleCategory
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    {M : Type*} [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] (P : C)

local notation "U" => centralInductionObj (C := C) k P
local notation "E" => endCounit (C := C) k P
local notation "D" => DualModuleCategory C M k
local notation "J" => centralActionObj (M := M) k (U)

variable (C) in
/-- The cofree family associated to a natural transformation, evaluated
on all the translates of an object. -/
def lift (t : 𝟭 M ⟶ actionLeft M P) (m : M) : m ⟶ (U).1 ⊙ₗ m :=
  (components k P m m).symm (fun i => t.app ((i.repᘁ : C) ⊙ₗ m))

private theorem test_lift_simple (t : 𝟭 M ⟶ actionLeft M P) (m : M) (i : SimpleClass C) :
    i.rep ⊴ₗ lift k C P t m ≫ test (U) E i.rep m = t.app (i.rep ⊙ₗ m) := by
  let j := fusionDualClass k i
  let e : (j.repᘁ : C) ≅ i.rep :=
    (@SimpleClass.repOfIso _ _ _ (j.repᘁ : C) (simple_rightDual k j.rep)).symm ≪≫
      eqToIso (congrArg SimpleClass.rep (fusionDualClass_involutive k i))
  have q : (j.repᘁ : C) ⊴ₗ lift k C P t m ≫ test (U) E (j.repᘁ) m = t.app ((j.repᘁ : C) ⊙ₗ m) := by
    rw [← components_apply, lift, Equiv.apply_symm_apply]
  apply (cancel_epi (e.hom ⊵ₗ m)).mp
  rw [← action_exchange_assoc, test_left, ← Category.assoc, q]
  exact (t.naturality _).symm

theorem test_lift (t : 𝟭 M ⟶ actionLeft M P) (m : M) (X : C) :
    X ⊴ₗ lift k C P t m ≫ test (U) E X m = t.app (X ⊙ₗ m) := by
  let : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  apply map_ext_simple k (actionRight C m) (X := X)
  intro i f
  change f ⊵ₗ m ≫ _ = f ⊵ₗ m ≫ _
  rw [← action_exchange_assoc, test_left, ← Category.assoc, test_lift_simple]
  exact (t.naturality _).symm

theorem lift_counit (t : 𝟭 M ⟶ actionLeft M P) (m : M) :
    lift k C P t m ≫ counit (U) E m = t.app m := by
  apply (cancel_epi (λₗ[C] m).hom).mp
  rw [actionUnitIso_hom_naturality_assoc, ← test_unit, ← Category.assoc, test_lift]
  exact (t.naturality _).symm

theorem lift_naturality (t : 𝟭 M ⟶ actionLeft M P) {m n : M} (f : m ⟶ n) :
    f ≫ lift k C P t n = lift k C P t m ≫ (U).1 ⊴ₗ f := by
  apply (components k P m n).injective
  funext i
  rw [components_apply, components_apply, actionHomRight_comp, actionHomRight_comp,
    Category.assoc, test_lift, Category.assoc, test_right, ← Category.assoc, test_lift]
  exact t.naturality _

theorem lift_compatible (t : 𝟭 M ⟶ actionLeft M P) (m : M) (X : C) :
    lift k C P t (X ⊙ₗ m) = X ⊴ₗ lift k C P t m ≫ (centralActionIso (U) X m).inv := by
  apply (components k P _ _).injective
  funext i
  let Y := (i.repᘁ : C)
  rw [components_apply, components_apply, test_lift, actionHomRight_comp, Category.assoc]
  apply (cancel_epi (αₗ Y X m).hom).mp
  have nat : (Y ⊗ X) ⊴ₗ lift k C P t m ≫ (αₗ Y X _).hom =
      (αₗ Y X m).hom ≫ Y ⊴ₗ X ⊴ₗ lift k C P t m := by
    rw [tensor_actionHomRight]; simp
  rw [← reassoc_of% nat, test_tensor, ← Category.assoc, test_lift]
  exact t.naturality _

local instance actionTracePreserves (X : C) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2

/-- Lift a natural transformation to a module transformation. -/
def ofNatural (t : 𝟭 M ⟶ actionLeft M P) : 𝟙_ D ⟶ J :=
  (ObjectProperty.homMk (show ModuleFunctor.id C M ⟶ ModuleFunctor.centralTranslation (U) from
    ⟨⟨lift k C P t, fun _ _ f => lift_naturality (C := C) k P t f⟩, fun X m => by
      change 𝟙 _ ≫ lift k C P t (X ⊙ₗ m) = X ⊴ₗ lift k C P t m ≫ (centralActionIso (U) X m).inv
      rw [Category.id_comp, lift_compatible]⟩)).mop

/-- Forget equivariance by applying the induction counit. -/
def toNatural (f : 𝟙_ D ⟶ J) : 𝟭 M ⟶ actionLeft M P where
  app m := f.unmop.hom.hom.app m ≫ counit (U) E m
  naturality {m n} a := by
    have q : a ≫ f.unmop.hom.hom.app n = f.unmop.hom.hom.app m ≫ (U).1 ⊴ₗ a :=
      f.unmop.hom.hom.naturality a
    change a ≫ _ ≫ _ = (_ ≫ _) ≫ P ⊴ₗ a
    rw [← Category.assoc, q, Category.assoc, counit_naturality, Category.assoc]

/-- Module transformations to the central translation induced from P are
ordinary natural transformations into translation by P. -/
def naturalEquiv : (𝟙_ D ⟶ J) ≃ₗ[k] (𝟭 M ⟶ actionLeft M P) where
  toFun := toNatural k P
  invFun := ofNatural k P
  left_inv f := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    apply NatTrans.ext
    funext m
    change lift k C P (toNatural k P f) m = f.unmop.hom.hom.app m
    apply (components k P m m).injective
    funext i
    rw [components_apply, components_apply, test_lift]
    have q := f.unmop.hom.comm (i.repᘁ) m
    change 𝟙 _ ≫ f.unmop.hom.hom.app ((i.repᘁ : C) ⊙ₗ m) =
      (i.repᘁ : C) ⊴ₗ f.unmop.hom.hom.app m ≫ (centralActionIso (U) (i.repᘁ) m).inv at q
    rw [Category.id_comp] at q
    change f.unmop.hom.hom.app _ ≫ _ = _
    rw [q, Category.assoc]
    rfl
  right_inv t := by
    apply NatTrans.ext
    funext m
    exact lift_counit (C := C) k P t m
  map_add' f g := by
    apply NatTrans.ext
    funext m
    exact Preadditive.add_comp _ _ _ _ _ _
  map_smul' r f := by
    apply NatTrans.ext
    funext m
    exact Linear.smul_comp _ _ _ _ _ _

/-- The action trace is the dimension of the indicated space of module transformations. -/
theorem action_character [Fintype (SimpleClass M)] (ss : ∀ m : M, IsFiniteSemisimple m) :
    Module.finrank k (𝟙_ D ⟶ J) =
      ∑ i : SimpleClass M, Module.finrank k (i.rep ⟶ P ⊙ₗ i.rep) := by
  let e := Semisimple.componentsLinearEquiv k (split_of_isAlgClosed M k) ss (𝟭 M) (actionLeft M P)
  rw [(naturalEquiv k P).finrank_eq, e.finrank_eq, Module.finrank_pi_fintype]
  rfl

end CatLib.FusionCenter.ActionProjection
