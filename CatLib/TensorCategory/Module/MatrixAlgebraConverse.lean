/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 23:19:13 +08:00
-/
module

public import CatLib.TensorCategory.Module.MatrixAlgebra
public import CatLib.TensorCategory.Module.RegularModuleHom
public import CatLib.TensorCategory.Module.AlgebraMorita

/-! # Algebras Morita equivalent to the tensor unit (EGNO 7.8.18)

A module equivalence carries the regular right module to a generator.
The free module adjunction identifies its internal endomorphism algebra
with the original algebra, including the multiplication and unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleInternalHom
open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj Limits
open Functor.LaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]

section
variable (A : Mon C) (F : RightModules A.X ⥤ C) [F.LeftLinear C] [F.Full] [F.Faithful]
local notation "R" => RightModules.regular A.X
local notation "X" => F.obj R

namespace MatrixImage

/-- The free module adjunction, transported through a fully faithful module functor. -/
def imageEquiv (Z : C) : (Z ⟶ A.X) ≃ (Z ⊗ X ⟶ X) :=
  ((RightModules.freeAdjunction A.X).homEquiv Z R).symm.trans
    ((Functor.FullyFaithful.ofFullyFaithful F).homEquiv.trans
      ((μₗIso F Z R).symm.homCongr (Iso.refl X)))

/-- The left action obtained by transporting regular multiplication. -/
def imageAction : A.X ⊗ X ⟶ X :=
  ModuleFunctor.mapAction F A.X (RightModules.actionMap R)

theorem imageEquiv_apply {Z : C} (f : Z ⟶ A.X) :
    imageEquiv A F Z f = f ▷ X ≫ imageAction A F := by
  change μₗ F Z R ≫ F.map (((RightModules.freeAdjunction A.X).homEquiv Z R).symm f) ≫ 𝟙 X =
    f ⊵ₗ X ≫ μₗ F A.X R ≫ F.map (RightModules.actionMap R)
  rw [Category.comp_id, μₗ_naturality_left_assoc, ← F.map_comp]
  congr 2
  apply Monad.Algebra.Hom.ext
  change f ▷ A.X ≫ (𝟙 A.X) ▷ A.X ≫ μ[A.X] = (f ⊗ₘ 𝟙 A.X) ≫ μ[A.X]
  rw [tensorHom_id, id_whiskerRight, Category.id_comp]

omit [F.Full] [F.Faithful] in
theorem imageAction_unit : η[A.X] ▷ X ≫ imageAction A F = (λ_ X).hom := by
  change η[A.X] ⊵ₗ X ≫ ModuleFunctor.mapAction F A.X (RightModules.actionMap R) = (λₗ[C] X).hom
  have h : η[A.X] ⊵ₗ R ≫ RightModules.actionMap R = (λₗ[C] R).hom := by
    apply Monad.Algebra.Hom.ext
    change (η[A.X] ⊗ₘ 𝟙 A.X) ≫ μ[A.X] = (λ_ A.X).hom
    rw [tensorHom_id, MonObj.one_mul]
  rw [ModuleFunctor.mapAction_unit, h, ← μₗ_unitality]

omit [F.Full] [F.Faithful] in
theorem imageAction_mul : μ[A.X] ▷ X ≫ imageAction A F =
    (α_ A.X A.X X).hom ≫ A.X ◁ imageAction A F ≫ imageAction A F := by
  have h : μ[A.X] ⊵ₗ R ≫ RightModules.actionMap R =
      (αₗ A.X A.X R).hom ≫ A.X ⊴ₗ RightModules.actionMap R ≫ RightModules.actionMap R := by
    apply Monad.Algebra.Hom.ext
    change (μ[A.X] ⊗ₘ 𝟙 A.X) ≫ μ[A.X] =
      (α_ A.X A.X A.X).hom ≫ (𝟙 A.X ⊗ₘ μ[A.X]) ≫ μ[A.X]
    rw [tensorHom_id, id_tensorHom, MonObj.mul_assoc]
  exact (ModuleFunctor.mapAction_mul F A.X (RightModules.actionMap R)).trans
    (by rw [h]; exact (ModuleFunctor.mapAction_twice F A.X (RightModules.actionMap R)).symm)

end MatrixImage

variable [RightRigidCategory C]
local notation "g" => regular X X

namespace MatrixImage

omit [F.LeftLinear C] [F.Full] [F.Faithful] in
theorem reg_apply {Z : C} (f : Z ⟶ X ⊗ Xᘁ) :
    (g).homEquiv f = f ▷ X ≫ (g).eval := (g).homEquiv_eq f

/-- Both objects represent the internal end of the image of the regular module. -/
def carrierIso : A.X ≅ X ⊗ Xᘁ where
  hom := (g).homEquiv.symm (imageAction A F)
  inv := (imageEquiv A F _).symm (g).eval
  hom_inv_id := by
    apply (imageEquiv A F _).injective
    rw [imageEquiv_apply, imageEquiv_apply, comp_whiskerRight, Category.assoc,
      ← imageEquiv_apply, Equiv.apply_symm_apply, ← reg_apply, Equiv.apply_symm_apply,
      id_whiskerRight, Category.id_comp]
  inv_hom_id := by
    apply (g).homEquiv.injective
    rw [reg_apply, reg_apply, comp_whiskerRight, Category.assoc, ← reg_apply, Equiv.apply_symm_apply,
      ← imageEquiv_apply, Equiv.apply_symm_apply, id_whiskerRight, Category.id_comp]


end MatrixImage

open MatrixImage

/-- A fully faithful module functor into the regular module category
identifies the algebra with the internal end of the regular module's image. -/
def matrixIsoOfFullyFaithful : A ≅ matrixAlgebra X := by
  let e := carrierIso A F
  have ev : e.hom ▷ X ≫ (g).eval = imageAction A F := by
    rw [← reg_apply]
    exact (g).homEquiv.apply_symm_apply _
  refine Mon.mkIso e ?_ ?_
  · change η[A.X] ≫ e.hom = identity (g)
    apply (g).homEquiv.injective
    rw [reg_apply, comp_whiskerRight, Category.assoc, ev, imageAction_unit]
    exact ((g).homEquiv.apply_symm_apply _).symm
  · change μ[A.X] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ composition (g) (g) (g)
    apply (g).homEquiv.injective
    have comp : composition (g) (g) (g) ▷ X ≫ (g).eval =
        (α_ _ _ X).hom ≫ (X ⊗ Xᘁ) ◁ (g).eval ≫ (g).eval := composition_eval (g) (g) (g)
    rw [reg_apply, reg_apply, comp_whiskerRight, comp_whiskerRight, Category.assoc, ev,
      imageAction_mul, Category.assoc, comp, ← tensorHom_id (e.hom ⊗ₘ e.hom),
      associator_naturality_assoc, tensorHom_id, tensorHom_def', Category.assoc]
    erw [← whisker_exchange_assoc e.hom (g).eval, ev, ← whiskerLeft_comp_assoc, ev]

end

/-- A module equivalence sends the regular right module to a generator. -/
theorem imageRegularGenerator (A : Mon C) (E : ModuleEquivalence C (RightModules A.X) C)
    (Y : C) : ∃ (Z : C) (f : Z ⊗ E.toFunctor.obj (RightModules.regular A.X) ⟶ Y), Epi f := by
  let F := E.toFunctor
  let M := F.objPreimage Y
  refine ⟨M.A, μₗ F M.A (RightModules.regular A.X) ≫ F.map (RightModules.actionMap M) ≫
    (F.objObjPreimageIso Y).hom, ?_⟩
  infer_instance

section
variable (C)
local notation "U" => Monad.forget (rightModuleMonad (Mon.X (Mon.trivial C)))

/-- Forgetting a unit action commutes with tensoring on the left. -/
@[instance_reducible] def forgetUnitLinear : (U).LeftLinear C := by
  letI : (U).LaxLeftLinear C := {
    μₗ := fun Z M => 𝟙 (Z ⊗ M.A)
    μₗ_naturality_left := by
      intro X Y f M
      change f ▷ M.A ≫ 𝟙 _ = 𝟙 _ ≫ (f ⊗ₘ 𝟙 M.A)
      simp
    μₗ_naturality_right := by
      intro X M N f
      change X ◁ f.f ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 X ⊗ₘ f.f)
      simp
    μₗ_associativity := by
      intro X Y M
      change 𝟙 _ ≫ (α_ X Y M.A).hom = (α_ X Y M.A).hom ≫ X ◁ 𝟙 _ ≫ 𝟙 _
      simp
    μₗ_unitality := by
      intro M
      change (λ_ M.A).hom = 𝟙 _ ≫ (λ_ M.A).hom
      simp }
  letI (X : C) (M : RightModules (Mon.trivial C).X) : IsIso (μₗ U X M) :=
    inferInstanceAs (IsIso (𝟙 (X ⊗ M.A)))
  exact leftLinearOfIsIso (C := C) U

/-- The unit axiom forces the right action to be the right unitor. -/
theorem unitAction (M : RightModules (Mon.trivial C).X) : M.a = (ρ_ M.A).hom := by
  have h := M.action.unit
  change M.A ◁ 𝟙 (𝟙_ C) ≫ M.a = (ρ_ M.A).hom at h
  simpa using h

/-- Forgetting the unique right action of the unit is a module equivalence. -/
def unitModuleEquivalence : ModuleEquivalence C (RightModules (Mon.trivial C).X) C where
  toFunctor := U
  linear := forgetUnitLinear C
  isEquivalence := {
    full := ⟨by
      intro M N f
      refine ⟨⟨f, ?_⟩, rfl⟩
      change f ▷ (𝟙_ C) ≫ N.a = M.a ≫ f
      rw [unitAction, unitAction]
      exact rightUnitor_naturality f⟩
    essSurj := ⟨fun Y => ⟨(rightModuleMonad (Mon.trivial C).X).free.obj Y, ⟨ρ_ Y⟩⟩⟩ }

end

variable [RightRigidCategory C]

/-- EGNO 7.8.18, forward direction with the corrected generator hypothesis. -/
def matrixMoritaUnit [Abelian C] (X : C)
    (gen : ∀ Y : C, ∃ (Z : C) (f : Z ⊗ X ⟶ Y), Epi f) :
    ModuleEquivalence C (RightModules (matrixAlgebra X).X) (RightModules (Mon.trivial C).X) :=
  (matrixModuleEquivalence X gen).inverse.trans (unitModuleEquivalence C).inverse

/-- EGNO 7.8.18, converse. The image of the regular module under a
Morita equivalence with the tensor unit gives the required generator. -/
theorem exists_matrixAlgebra_of_moduleEquivalence (A : Mon C)
    (E : ModuleEquivalence C (RightModules A.X) (RightModules (Mon.trivial C).X)) :
    ∃ X : C, (∀ Y : C, ∃ (Z : C) (f : Z ⊗ X ⟶ Y), Epi f) ∧ Nonempty (A ≅ matrixAlgebra X) := by
  let F := E.trans (unitModuleEquivalence C)
  exact ⟨_, imageRegularGenerator A F, ⟨matrixIsoOfFullyFaithful A F.toFunctor⟩⟩

/-- The same conclusion from the two inverse bimodules in the algebraic
Morita criterion, when relative tensor products exist. -/
theorem exists_matrixAlgebra_of_morita [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    (A : Mon C) (h : AlgebraMoritaEquivalent A (Mon.trivial C)) :
    ∃ X : C, (∀ Y : C, ∃ (Z : C) (f : Z ⊗ X ⟶ Y), Epi f) ∧ Nonempty (A ≅ matrixAlgebra X) := by
  obtain ⟨E⟩ := (algebraMoritaEquivalent_iff _ _).mp h
  exact exists_matrixAlgebra_of_moduleEquivalence A E

end CatLib.ModuleInternalHom
