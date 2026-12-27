/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Semisimple.Exact
public import CatLib.FusionCategory.Grothendieck.FusionRules
public import CatLib.FusionCategory.Unitarity.Lifting.SemisimpleCStarBridge.Properties
public import CatLib.TensorCategory.UnitaryModule

/-! # Recognizing unitary module categories

A bilinear action on a finite semisimple C*-category is unitary as soon
as it respects adjoints and has a unitary associator. The triangle gives
the unit constraint, and semisimplicity gives exactness in the acting
variable. The action of the unit is unitarily isomorphic to the identity.
-/

public section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction DaggerCategory
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

namespace Unitary.Modules.DaggerAction

/-- In the presence of a unitary monoidal structure, the action triangle
already determines a unitary module unitor. -/
theorem of_assoc {C M : Type*} [Category* C] [Category* M] [MonoidalCategory C]
    [DaggerCategory C] [DaggerCategory M] [MonoidalLeftAction C M]
    [UnitaryMonoidalCategory C]
    (d : ∀ ⦃X Y : C⦄ ⦃m n : M⦄ (f : X ⟶ Y) (g : m ⟶ n),
      dagger (f ⊙ₗₘ g) = dagger f ⊙ₗₘ dagger g)
    (a : ∀ (X Y : C) (m : M), IsUnitaryIso (αₗ X Y m)) : DaggerAction C M := by
  refine of_actionHom d a fun m => ?_
  have left {X Y : C} (f : X ⟶ Y) (n : M) : dagger (f ⊵ₗ n) = dagger f ⊵ₗ n := by
    simpa [dagger_id] using d f (𝟙 n)
  have right (X : C) {m n : M} (g : m ⟶ n) : dagger (X ⊴ₗ g) = X ⊴ₗ dagger g := by
    simpa [dagger_id] using d (𝟙 X) g
  have h := congrArg dagger (rightUnitor_actionHom (𝟙_ C) m)
  have u : dagger (ρ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C)).inv :=
    UnitaryMonoidalCategory.rightUnitor_unitary _
  rw [left, u, dagger_comp, right, a _ _ _] at h
  change dagger (λₗ[C] m).hom = (λₗ[C] m).inv
  suffices e : 𝟙_ C ⊴ₗ dagger (λₗ[C] m).hom = 𝟙_ C ⊴ₗ (λₗ[C] m).inv by
    rw [unit_actionHomRight, unit_actionHomRight, cancel_epi, cancel_mono] at e
    exact e
  rw [← cancel_mono (αₗ (𝟙_ C) (𝟙_ C) m).inv, ← h, ← cancel_epi ((ρ_ (𝟙_ C)).hom ⊵ₗ m),
    hom_inv_actionHomLeft, rightUnitor_actionHom]
  simp

end Unitary.Modules.DaggerAction

namespace TensorCategory
open Unitary.Modules

variable {M : Type*} [Category* M] [Preadditive M] [Linear ℂ M]
    [DaggerCategory M] [DaggerLinear M]

/-- A finite list covering the objects with scalar endomorphisms
characterizes finiteness for a semisimple C*-category. -/
theorem IsSemisimpleCStarCategory.finite_iff [IsSemisimpleCStarCategory M] :
    AdmitsFiniteAbelian ℂ M ↔
      ∃ (n : ℕ) (S : Fin n → M), ∀ X : M,
        Function.Bijective (algebraMap ℂ (End X)) → ∃ i, Nonempty (X ≅ S i) := by
  have := IsSemisimpleCStarCategory.isLocallyFinite M
  constructor
  · intro h
    have := IsSemisimpleCStarCategory.isSemisimple M
    let := AdmitsLocallyFinite.toAbelian ℂ M
    obtain ⟨n, S, _, hS⟩ := AdmitsFiniteAbelian.simple_representatives (k := ℂ) (C := M)
    exact ⟨n, S, fun X hx => hS X ((HasSimpleBiproducts.semisimple X).simple_of_scalar_end ℂ hx)⟩
  · rintro ⟨n, S, hS⟩
    have := IsSemisimpleCStarCategory.hasFiniteBiproducts (C := M)
    exact SemisimpleAbelian.isFiniteAbelian_of_schur ℂ
      (fun X : M => Function.Bijective (algebraMap ℂ (End X)))
      (fun hx hy f hf => isIso_of_ne_zero_of_scalar_end
        (fun _ _ g hg => IsProperDagger.eq_zero_of_dagger_comp_self g hg) hx hy f hf)
      (fun X Y _ _ => AdmitsLocallyFinite.finite_hom (k := ℂ) X Y)
      IsSemisimpleCStarCategory.exists_simples_biproduct S fun X hx => Or.inr (hS X hx)

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [AdmitsFusion ℂ C] [DaggerCategory C] [DaggerLinear C]
    [IsUnitaryFusion C] [MonoidalLeftAction C M]

/-- No separate assumption on the unit action or exactness is necessary. -/
theorem isUnitaryModuleCategory_iff :
    IsUnitaryModuleCategory C M ↔
      IsSemisimpleCStarCategory M ∧
      (∃ (n : ℕ) (S : Fin n → M), ∀ X : M,
        Function.Bijective (algebraMap ℂ (End X)) → ∃ i, Nonempty (X ≅ S i)) ∧
      ActionLinear ℂ C M ∧
      (∀ ⦃X Y : C⦄ ⦃m n : M⦄ (f : X ⟶ Y) (g : m ⟶ n),
        dagger (f ⊙ₗₘ g) = dagger f ⊙ₗₘ dagger g) ∧
      ∀ (X Y : C) (m : M), IsUnitaryIso (αₗ X Y m) := by
  constructor
  · intro h
    have := h.finite_semisimple.2
    have := h.positive
    have hc := IsSemisimpleCStarCategory.of_isCStarCat M
    exact ⟨hc, IsSemisimpleCStarCategory.finite_iff.mp h.finite_semisimple.1, h.toActionLinear,
      fun _ _ _ _ f g => DaggerAction.dagger_actionHom f g, DaggerAction.assoc⟩
  · rintro ⟨hc, hf, hl, hd, ha⟩
    have hm := IsSemisimpleCStarCategory.finite_iff.mpr hf
    have := AdmitsMultifusion.toHasSimpleBiproducts ℂ (C := C)
    have he (m : M) : PreservesFiniteLimits (actionRight C m) ∧
        PreservesFiniteColimits (actionRight C m) := by
      have : (actionRight C m).Additive := ⟨fun {_ _ f g} => hl.add_actionHomLeft f g m⟩
      exact AdmitsLocallyFinite.exact_of_semisimple ℂ _
    exact {
      toAdmitsLocallyFinite := inferInstance
      toActionLinear := hl
      preservesFiniteLimits_actionRight := fun m => (he m).1
      preservesFiniteColimits_actionRight := fun m => (he m).2
      finite_semisimple := ⟨hm, IsSemisimpleCStarCategory.isSemisimple M⟩
      positive := inferInstance
      toDaggerAction := DaggerAction.of_assoc hd ha }

/-- The action of the unit is a linear dagger equivalence with the
identity functor as quasi-inverse and unitary comparison maps. -/
theorem IsUnitaryModuleCategory.unit_action [h : IsUnitaryModuleCategory C M] :
    let F := actionLeft M (𝟙_ C)
    F.Additive ∧ F.Linear ℂ ∧ Unitary.PreservesDagger F ∧
    ∃ e : F ≅ 𝟭 M, ∀ m, IsUnitaryIso (e.app m) := by
  exact ⟨⟨fun {_ _ f g} => h.actionHomRight_add _ f g⟩,
    ⟨fun f a => h.actionHomRight_smul a _ f⟩, fun f => (DaggerAction.acted _ f).symm,
    actionUnitNatIso C M, DaggerAction.unit⟩

end TensorCategory
end CatLib
