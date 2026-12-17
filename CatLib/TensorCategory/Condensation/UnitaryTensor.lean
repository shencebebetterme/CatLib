/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 04:56:41 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.DaggerModuleEquivalence
public import CatLib.TensorCategory.Condensation.ExtensionEquivalence
public import CatLib.TensorCategory.Condensation.FreeTensor
public import CatLib.TensorCategory.Module.RegularAlgebraModule
public import CatLib.CategoryTheory.Monoidal.TensorRepresentatives
public import CatLib.TensorCategory.Unitary.CoisometricTensorator

/-! # The unitary tensor product of Q-system modules

Choose the balanced quotient `q : M ⊗ N → M ⊗_A N` coisometrically. The
quotients and the regular module lift the algebraic monoidal structure to
dagger modules. Associativity descends through the coisometries, and the
left and right unit constraints descend from the two module actions.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsNormalizedQSystem
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits RightModules
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C] [UnitaryMonoidalCategory C]
  {A : C} [MonObj A] (h : IsNormalizedQSystem A)

/-- Tensoring on the left preserves dagger modules. The free comparison
`(X ⊗ Y) ⊗ A ≅ X ⊗ (Y ⊗ A)` is the ambient unitary associator. -/
theorem daggerModule_tensorModule (X : C) {M : RightModules A} (m : h.daggerModule M) :
    h.daggerModule (tensorModule A X M) := by
  obtain ⟨Y, s, hs⟩ := (h.daggerModule_iff_free_daggerRetract M).mp m
  let e : (rightModuleMonad A).free.obj (X ⊗ Y) ≅ tensorModule A X ((rightModuleMonad A).free.obj Y) :=
    tensorModuleAssoc A X Y (regular A)
  let t := (s.map (actionLeft (RightModules A) X)).trans e.symm.retract
  apply h.daggerModule_of_retract (h.daggerModule_free (X ⊗ Y)) t
  change dagger ((𝟙 X ⊗ₘ s.i.f) ≫ (α_ X Y A).inv) = (α_ X Y A).hom ≫ (𝟙 X ⊗ₘ s.r.f)
  erw [DaggerCategory.dagger_comp, show dagger (α_ X Y A).inv = _ from
      (UnitaryMonoidalCategory.associator_unitary X Y A).symm,
    UnitaryMonoidalCategory.tensor_dagger, DaggerCategory.dagger_id, hs]
  rfl

section Tensor
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [UnitaryMonoidalCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [IsIdempotentComplete C]
  [BraidedCategory C] [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)] {A : C} [MonObj A] [IsCommMonObj A]
  (h : IsNormalizedQSystem A)
local notation "DM" => h.daggerModule.FullSubcategory

/-- Representatives of `M ⊗_A N` in dagger modules with coisometric quotient map.
The target automorphism normalizing the quotient is a module map. -/
theorem exists_coisometric_tensor (M N : DM) :
    ∃ (P : DM) (e : M.obj ⊗ N.obj ≅ P.obj),
      IsCoisometry (tensorQuotient M.obj N.obj ≫ e.hom.f) := by
  let e := h.daggerModule.ι.objObjPreimageIso (M.obj ⊗ N.obj)
  let P := h.daggerModule.ι.objPreimage (M.obj ⊗ N.obj)
  let R : DM := ⟨tensorModule A M.obj.A N.obj, h.daggerModule_tensorModule _ N.property⟩
  let raw : R.obj ⟶ M.obj ⊗ N.obj := {
    f := tensorQuotient M.obj N.obj
    h := (tensorQuotient_action M.obj N.obj).trans (Category.assoc ..).symm }
  let q : R ⟶ P := ObjectProperty.homMk (raw ≫ e.inv)
  let U := h.daggerForget
  have : Epi (U.map q) := by
    change Epi (tensorQuotient M.obj N.obj ≫ (rightModuleMonad A).forget.map e.inv)
    infer_instance
  let : Epi q := U.epi_of_epi_map inferInstance
  let := h.moduleCStar
  let : FiniteDimensional ℂ (P ⟶ P) := FiniteDimensional.of_injective (U.mapLinearMap ℂ) U.map_injective
  obtain ⟨w, hw⟩ := CStarCategory.exists_coisometric_epi q
  exact ⟨P, e.symm ≪≫ h.daggerModule.ι.mapIso w, by
    have d := congrArg (fun t : P ⟶ P => t.hom.f) hw
    change dagger ((tensorQuotient M.obj N.obj ≫ e.inv.f) ≫ w.hom.hom.f) ≫
      ((tensorQuotient M.obj N.obj ≫ e.inv.f) ≫ w.hom.hom.f) = 𝟙 P.obj.A at d
    change dagger (tensorQuotient M.obj N.obj ≫ e.inv.f ≫ w.hom.hom.f) ≫
      (tensorQuotient M.obj N.obj ≫ e.inv.f ≫ w.hom.hom.f) = _
    simpa only [Category.assoc] using d⟩

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [IsIdempotentComplete C] in
/-- The regular module is a dagger module via the unitary isomorphism `𝟙 ⊗ A ≅ A`. -/
theorem daggerModule_unit : h.daggerModule (𝟙_ (RightModules A)) :=
  h.daggerModule_of_retract (h.daggerModule_free (𝟙_ C)) (freeTensorUnitIso A).symm.retract
    (UnitaryMonoidalCategory.leftUnitor_unitary A).symm

/-- Lift the algebraic tensor and regular unit using coisometric representatives. -/
def tensorRepresentatives : TensorRepresentatives h.daggerModule.ι where
  tensor M N := (h.exists_coisometric_tensor M N).choose
  tensorIso M N := (h.exists_coisometric_tensor M N).choose_spec.choose
  unit := ⟨_, h.daggerModule_unit⟩
  unitIso := Iso.refl _

instance daggerMonoidal : MonoidalCategory DM := h.tensorRepresentatives.monoidal
instance daggerInclusionMonoidal : h.daggerModule.ι.Monoidal := h.tensorRepresentatives.functorMonoidal

/-- The tensorator of the carrier functor is the normalized balanced quotient `q`. -/
theorem tensorator_coisometry (M N : DM) : IsCoisometry (Functor.LaxMonoidal.μ h.daggerForget M N) := by
  change IsCoisometry (Functor.LaxMonoidal.μ (rightModuleMonad A).forget _ _ ≫
    (h.tensorRepresentatives.tensorIso M N).hom.f)
  rw [forget_tensorator]
  exact (h.exists_coisometric_tensor M N).choose_spec.choose_spec

/-- For unitary ambient braiding, balanced tensoring preserves adjoints and
the associator and both unit constraints of dagger modules are unitary. -/
theorem unitaryMonoidal (ub : ∀ X Y : C, IsUnitaryIso (β_ X Y)) : UnitaryMonoidalCategory DM := by
  let J := h.daggerModule.ι
  let U := (rightModuleMonad A).forget
  apply UnitaryMonoidalCategory.ofCoisometricTensorator h.daggerForget (fun _ => rfl) h.tensorator_coisometry
  · intro M
    have w := Functor.LaxMonoidal.left_unitality J M
    change (λ_ M.obj).hom = (𝟙 _ ▷ M.obj) ≫ Functor.LaxMonoidal.μ J _ _ ≫ J.map (λ_ M).hom at w
    rw [id_whiskerRight, Category.id_comp] at w
    change IsCoisometry ((Functor.LaxMonoidal.μ U _ _ ≫ U.map (Functor.LaxMonoidal.μ J _ _)) ≫ U.map _)
    rw [Category.assoc, ← U.map_comp, ← w, forget_tensorator]
    change IsCoisometry (tensorQuotient (𝟙_ (RightModules A)) M.obj ≫ (λ_ M.obj).hom.f)
    rw [LocalModules.quotient_leftUnitor]
    exact (ub A M.obj.A).coisometry.comp (h.action_coisometry M.property)
  · intro M
    have w := Functor.LaxMonoidal.right_unitality J M
    change (ρ_ M.obj).hom = (M.obj ◁ 𝟙 _) ≫ Functor.LaxMonoidal.μ J _ _ ≫ J.map (ρ_ M).hom at w
    rw [whiskerLeft_id, Category.id_comp] at w
    change IsCoisometry ((Functor.LaxMonoidal.μ U _ _ ≫ U.map (Functor.LaxMonoidal.μ J _ _)) ≫ U.map _)
    rw [Category.assoc, ← U.map_comp, ← w, forget_tensorator]
    change IsCoisometry (tensorQuotient M.obj (𝟙_ (RightModules A)) ≫ (ρ_ M.obj).hom.f)
    rw [LocalModules.quotient_rightUnitor]
    exact h.action_coisometry M.property

end Tensor
end CatLib.IsNormalizedQSystem
