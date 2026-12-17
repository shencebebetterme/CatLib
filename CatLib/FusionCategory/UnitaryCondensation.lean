/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 05:00:13 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.UnitaryTensor
public import CatLib.FusionCategory.LocalModuleFusion
public import CatLib.FusionCategory.Equivalence
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift

/-! # Unitary fusion and unitary local braiding under condensation

For a connected commutative normalized Q-system in a unitary braided
fusion category, the dagger modules give a unitary fusion realization
of `C_A`. Its local modules have unitary braiding and realize `C_A⁰`.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsNormalizedQSystem
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [UnitaryFusionCategory C] [BraidedCategory C]
  {A : C} [MonObj A] [IsCommMonObj A] (h : IsNormalizedQSystem A)
  (ub : ∀ X Y : C, IsUnitaryIso (β_ X Y)) (connected : Module.finrank ℂ (𝟙_ C ⟶ A) = 1)
local notation "DM" => h.daggerModule.FullSubcategory
local notation "LM" => h.localDaggerModules.FullSubcategory

/-- The coisometric relative tensor and the ambient C*-norm make the dagger
modules over a connected commutative Q-system into a unitary fusion category. -/
@[instance_reducible] def moduleUnitaryFusion : UnitaryFusionCategory DM := by
  letI := RightModules.fusion ℂ A (h.connectedEtale ℂ connected)
  letI := RightModules.rigid ℂ A h.separable
  let e := h.daggerEquivalence
  letI : e.functor.Monoidal := h.daggerInclusionMonoidal
  let : e.functor.Additive := inferInstanceAs h.daggerModule.ι.Additive
  let : e.functor.Linear ℂ := inferInstanceAs (h.daggerModule.ι.Linear ℂ)
  exact { toFusionCategory := FusionCategory.ofMonoidalEquivalence ℂ e
          cstar := h.moduleCStar
          unitaryMonoidal := h.unitaryMonoidal ub }

instance localDaggerMonoidal : h.localDaggerModules.IsMonoidal where
  prop_unit := ObjectProperty.prop_unit (IsLocalModule A)
  prop_tensor M N hm hn := by
    let e := h.tensorRepresentatives.tensorIso M N
    let : IsIso e.inv.f := (rightModuleMonad A).forget.map_isIso e.inv
    exact isLocalModule_of_mono e.inv (ObjectProperty.prop_tensor
      (P₁ := IsLocalModule A) (P₂ := IsLocalModule A) (Q := IsLocalModule A) hm hn)

instance localEquivalenceMonoidal : h.localDaggerEquivalence.functor.Monoidal :=
  monoidalLift (IsLocalModule A) (h.localDaggerModules.ι ⋙ h.daggerModule.ι) (fun X => X.property)

instance localDaggerBraided : BraidedCategory LM := BraidedCategory.ofFullyFaithful h.localDaggerEquivalence.functor

instance localEquivalenceBraided : h.localDaggerEquivalence.functor.Braided where
  braided X Y := by simp +instances [localDaggerBraided, BraidedCategory.ofFullyFaithful, BraidedCategory.ofFaithful]

/-- The local C*-category is fusion. Its tensor product and adjoint are the
restrictions of those on all dagger modules. -/
@[instance_reducible] def localUnitaryFusion : UnitaryFusionCategory LM := by
  letI := LocalModules.braidedFusion ℂ A (h.connectedEtale ℂ connected)
  letI := (LocalModules.braidedFusion ℂ A (h.connectedEtale ℂ connected)).rigid
  let e := h.localDaggerEquivalence
  letI : e.functor.Monoidal := h.localEquivalenceMonoidal
  let : e.functor.Additive := {map_add := by intros; rfl}
  let : e.functor.Linear ℂ := {map_smul := by intros; rfl}
  letI := h.moduleCStar
  letI := h.localModuleCStar
  letI := h.unitaryMonoidal ub
  exact {
    toFusionCategory := FusionCategory.ofMonoidalEquivalence ℂ e
    cstar := h.localModuleCStar
    unitaryMonoidal := {
      tensor_dagger := fun f g => ObjectProperty.hom_ext _ (UnitaryMonoidalCategory.tensor_dagger f.hom g.hom)
      associator_unitary := fun X Y Z => ObjectProperty.hom_ext _ (UnitaryMonoidalCategory.associator_unitary X.obj Y.obj Z.obj)
      leftUnitor_unitary := fun X => ObjectProperty.hom_ext _ (UnitaryMonoidalCategory.leftUnitor_unitary X.obj)
      rightUnitor_unitary := fun X => ObjectProperty.hom_ext _ (UnitaryMonoidalCategory.rightUnitor_unitary X.obj) } }

include ub in
/-- The braiding of local dagger modules satisfies `c̄† = c̄⁻¹`. -/
theorem localBraiding_unitary (M N : LM) :
    letI := h.localModuleCStar
    IsUnitaryIso (β_ M N) := by
  let := h.localModuleCStar
  let G := h.localDaggerEquivalence.functor
  let V := LocalModules.forget A
  let F := G ⋙ V
  let : V.LaxBraided := {
    braided X Y := by
      rw [LocalModules.forget_tensorator, LocalModules.forget_tensorator]
      exact LocalModules.quotient_braiding A X Y }
  have q (X Y : LM) : IsCoisometry (μ F X Y) := by
    change IsCoisometry (_ ≫ V.map (μ G X Y))
    rw [LocalModules.forget_tensorator]
    have w := h.tensorator_coisometry X.obj Y.obj
    change IsCoisometry (Functor.LaxMonoidal.μ (rightModuleMonad A).forget _ _ ≫ _) at w
    rw [RightModules.forget_tensorator] at w
    change IsCoisometry (RightModules.tensorQuotient X.obj.obj Y.obj.obj ≫
      ((μ h.daggerModule.ι X.obj Y.obj).f ≫ 𝟙 _))
    rw [Category.comp_id]
    exact w
  have law := Functor.LaxBraided.braided (F := F) M N
  have b : IsCoisometry (F.map (β_ M N).hom) := (q M N).of_comp
    (law ▸ (ub _ _).coisometry.comp (q N M))
  apply F.map_injective
  exact IsCoisometry.unitary (e := F.mapIso (β_ M N)) b

end CatLib.IsNormalizedQSystem
