/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 07:02:40 +08:00
-/
module

public import CatLib.TensorCategory.Module.DualCenterAction
public import CatLib.FusionCategory.Center.Linear

/-! # The tensorator and braiding of the central action

The tensorator for central translations is the action associator
`Z ⊙ (W ⊙ m) ≅ (Z ⊗ W) ⊙ m`. The crossing in the dual is the inverse
of the opposite crossing in the acting center.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.Monoidal
open scoped MonoidalLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] (C M : Type*) [Category* C] [MonoidalCategory C] [Category* M]
  [Abelian M] [Linear k M] [MonoidalLeftAction C M]
  [∀ X : C, (actionLeft M X).Linear k] [∀ X : C, PreservesFiniteColimits (actionLeft M X)]
local notation "D" => DualModuleCategory C M k
local notation "J" => centerAction (C := C) (M := M) (k := k)
local notation "L" => curriedActionMop C M
local notation "T" => ModuleFunctor.toActionCenter C M

/-- Lift an isomorphism of action crossings to an isomorphism of module functors. -/
def liftActionIso {P Q : ModuleFunctor C M M} (e : (T).obj (mop P) ≅ (T).obj (mop Q)) : P ≅ Q where
  hom := ModuleFunctor.liftActionMap C M e.hom
  inv := ModuleFunctor.liftActionMap C M e.inv
  hom_inv_id := ModuleFunctor.Hom.ext (congrArg (fun t => t.f.unmop) e.hom_inv_id)
  inv_hom_id := ModuleFunctor.Hom.ext (congrArg (fun t => t.f.unmop) e.inv_hom_id)

/-- The relative crossing of a central translation is the image of its original half-braiding. -/
def translationComparison (Z : Center C) :
    (T).obj (mop (ModuleFunctor.centralTranslation Z)) ≅ (RelativeCenter.push L).obj Z :=
  RelativeCenter.isoMk (Iso.refl _) fun X => by
    simp only [Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
    apply Quiver.Hom.unmop_inj
    ext m
    rfl

/-- The central unit comparison has component `m ≅ 𝟙 ⊙ m`. -/
def centerActionUnit : 𝟙_ (Center D) ≅ (J).obj (𝟙_ _) := by
  let v := (εIso T).symm ≪≫ RelativeCenter.pushUnitIso L ≪≫ (translationComparison C M (𝟙_ _)).symm
  have hv : v.hom.f = Functor.LaxMonoidal.ε L := by
    change 𝟙 _ ≫ Functor.LaxMonoidal.ε L ≫ 𝟙 _ = _
    simp
  let e := liftActionIso C M (P := ModuleFunctor.id C M) (Q := ModuleFunctor.centralTranslation (𝟙_ (Center C)))
    (RelativeCenter.isoMk (εIso L) (fun X => by rw [εIso_hom, ← hv]; exact v.hom.comm X))
  let d : 𝟙_ D ≅ centralActionObj k (𝟙_ (Center C)) := (ObjectProperty.isoMk _ e).mop
  refine Center.isoMk (X := 𝟙_ (Center D)) (Y := (J).obj (𝟙_ _)) ⟨d.hom, fun P => ?_⟩
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  change (λₗ[C] _).inv ≫ μₗ P.unmop.obj.toFunctor (𝟙_ C) m =
    (𝟙 _ ≫ 𝟙 _) ≫ P.unmop.obj.toFunctor.map (λₗ[C] m).inv
  simp

/-- The tensorator `J(Z) ⊗ J(W) ≅ J(Z ⊗ W)` acts by the inverse action associator. -/
def centerActionTensor (Z W : Center C) : (J).obj Z ⊗ (J).obj W ≅ (J).obj (Z ⊗ W) := by
  let v := (μIso T (mop (ModuleFunctor.centralTranslation Z)) (mop (ModuleFunctor.centralTranslation W))).symm ≪≫
    (translationComparison C M Z ⊗ᵢ translationComparison C M W) ≪≫
    RelativeCenter.pushTensorIso L Z W ≪≫ (translationComparison C M (Z ⊗ W)).symm
  have hv : v.hom.f = Functor.LaxMonoidal.μ L Z.1 W.1 := by
    change 𝟙 _ ≫ (𝟙 _ ▷ _ ≫ _ ◁ 𝟙 _) ≫ Functor.LaxMonoidal.μ L Z.1 W.1 ≫ 𝟙 _ = _
    simp
  let e := liftActionIso C M (P := (ModuleFunctor.centralTranslation W).comp (ModuleFunctor.centralTranslation Z))
    (Q := ModuleFunctor.centralTranslation (Z ⊗ W)) (RelativeCenter.isoMk (μIso L Z.1 W.1) (fun X => by
    rw [μIso_hom, ← hv]; exact v.hom.comm X))
  let d : centralActionObj (M := M) k Z ⊗ centralActionObj k W ≅ centralActionObj k (Z ⊗ W) :=
    (ObjectProperty.isoMk _ e).mop
  refine Center.isoMk (X := (J).obj Z ⊗ (J).obj W) (Y := (J).obj (Z ⊗ W)) ⟨d.hom, fun P => ?_⟩
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  change (αₗ Z.1 W.1 _).inv ≫ μₗ P.unmop.obj.toFunctor (Z.1 ⊗ W.1) m =
    (𝟙 _ ≫ Z.1 ⊴ₗ μₗ P.unmop.obj.toFunctor W.1 m ≫ 𝟙 _ ≫ μₗ P.unmop.obj.toFunctor Z.1 _ ≫ 𝟙 _) ≫
      P.unmop.obj.toFunctor.map (αₗ Z.1 W.1 m).inv
  simp

instance : (J).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := centerActionUnit k C M
  μIso := centerActionTensor k C M
  μIso_hom_natural_left := by
    intro Z W f U
    apply Center.ext
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact congrArg Quiver.Hom.unmop (Functor.LaxMonoidal.μ_natural_left L f.f U.1)
  μIso_hom_natural_right := by
    intro Z W U f
    apply Center.ext
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact congrArg Quiver.Hom.unmop (Functor.LaxMonoidal.μ_natural_right L U.1 f.f)
  associativity := by
    intro Z W U
    apply Center.ext
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact congrArg Quiver.Hom.unmop (Functor.LaxMonoidal.associativity L Z.1 W.1 U.1)
  left_unitality := by
    intro Z
    apply Center.ext
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact congrArg Quiver.Hom.unmop (Functor.LaxMonoidal.left_unitality L Z.1)
  right_unitality := by
    intro Z
    apply Center.ext
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact congrArg Quiver.Hom.unmop (Functor.LaxMonoidal.right_unitality L Z.1) }

/-- With the reverse braiding on the dual center, the central action
is braided. At a module object its braid equation reduces to
`α⁻¹ ≫ (c_{Z,W} ⊙ id) = (α⁻¹ ≫ (c_{Z,W} ⊙ id) ≫ α) ≫ α⁻¹`. -/
@[instance_reducible] def centerActionBraided : letI := reverseBraiding (Center D); (J).Braided := by
  letI := reverseBraiding (Center D)
  refine { braided := fun Z W => ?_ }
  apply Center.ext
  change _ = (Center.braiding ((J).obj W) ((J).obj Z)).inv.f ≫ (centerActionTensor k C M W Z).hom.f
  rw [show (Center.braiding ((J).obj W) ((J).obj Z)).inv.f = (((J).obj W).2.β ((J).obj Z).1).inv from
    IsIso.Iso.inv_hom _]
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  change (αₗ Z.1 W.1 m).inv ≫ (Z.2.β W.1).hom ⊵ₗ m =
    (centralActionIso Z W.1 m).hom ≫ (αₗ W.1 Z.1 m).inv
  simp [centralActionIso]

variable [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, (actionLeft M X).Additive] [∀ m : M, (actionRight C m).Linear k]

instance [∀ m : M, (actionRight C m).Additive] : (J).Additive where
  map_add {Z W f g} := by
    apply Center.ext
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    exact (actionRight C m).map_add (f := f.f) (g := g.f)

instance : (J).Linear k where
  map_smul {Z W} f r := by
    apply Center.ext
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    exact (actionRight C m).map_smul r f.f

end CatLib.DualModuleCategory
