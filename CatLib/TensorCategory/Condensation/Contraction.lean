/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:39:58 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.QuotientSection
public import CatLib.TensorCategory.Condensation.ExtensionEquivalence
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Contracting through a separable tensor quotient

For the quotient `q : M ⊗ N ⟶ M ⊗_A N`, let `j` be the splitting induced by
a right-linear section `i : M ⟶ M ⊗ A` of the action. If a form `t : A ⟶ 𝟙`
satisfies `(id ⊗ t)i = id`, then contracting the next two tensor factors after `j`
agrees with contracting over `A`. This is the step needed to lift a duality cup.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false

open Functor.LaxMonoidal in
/-- A form `v : N ⊗ P ⟶ 𝟙` maps to a left `F(𝟙)`-linear pairing under
any lax monoidal functor. -/
theorem lax_form_linear {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal]
    {N P : C} (v : N ⊗ P ⟶ 𝟙_ C) :
    (μ F (𝟙_ C) N ≫ F.map (λ_ N).hom) ▷ F.obj P ≫ μ F N P ≫ F.map v =
      (α_ _ _ _).hom ≫ F.obj (𝟙_ C) ◁ (μ F N P ≫ F.map v) ≫
        μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom := by
  rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc, ← F.map_comp,
    leftUnitor_whiskerRight, Category.assoc, ← leftUnitor_naturality]
  simp only [Functor.map_comp, whiskerLeft_comp, Category.assoc, associativity_assoc,
    μ_natural_right_assoc]

namespace RightModules
open MonObj
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    {A : C} [MonObj A] (M N P : RightModules A) (t : A ⟶ 𝟙_ C)

omit [BraidedCategory C] in
/-- If the Casimir element contracts with `t` to the algebra unit,
the induced free-module section contracts to `id_M`. -/
theorem liftMap_counit (s : A ⟶ A ⊗ A) (hs : IsBimoduleComultiplication s)
    (split : s ≫ μ[A] = 𝟙 A) (counit : η[A] ≫ s ≫ A ◁ t ≫ (ρ_ A).hom = η[A]) :
    (rightModuleSeparation s hs split).liftMap M ≫ M.A ◁ t ≫ (ρ_ M.A).hom = 𝟙 M.A := by
  change (((ρ_ M.A).inv ≫ M.A ◁ η[A]) ≫
      (M.A ◁ s ≫ (α_ M.A A A).inv) ≫ M.a ▷ A) ≫ M.A ◁ t ≫ (ρ_ M.A).hom = _
  calc
    _ = (ρ_ M.A).inv ≫ M.A ◁ (η[A] ≫ s ≫ A ◁ t ≫ (ρ_ A).hom) ≫ M.a := by
      simp only [Category.assoc]
      rw [← whisker_exchange_assoc M.a t]
      monoidal
    _ = 𝟙 _ := by
      rw [counit, show M.A ◁ η[A] ≫ M.a = (ρ_ M.A).hom from M.action.unit, Iso.inv_hom_id]

variable (i : M ⟶ (rightModuleMonad A).free.obj M.A)

/-- A left-linear pairing absorbs the balanced projector through the right action. -/
theorem balancedProjector_contraction (hi : i.f ≫ M.A ◁ t ≫ (ρ_ M.A).hom = 𝟙 M.A)
    (f : N.A ⊗ P.A ⟶ A)
    (hf : N.action.braidedLeftAction ▷ P.A ≫ f = (α_ A N.A P.A).hom ≫ A ◁ f ≫ μ[A]) :
    balancedProjector M N i ▷ P.A ≫ (α_ _ _ _).hom ≫ M.A ◁ (f ≫ t) ≫ (ρ_ M.A).hom =
      (α_ _ _ _).hom ≫ M.A ◁ f ≫ M.a := by
  have lin : M.a ≫ i.f = i.f ▷ A ≫ (α_ M.A A A).hom ≫ M.A ◁ μ[A] := i.h.symm
  unfold balancedProjector
  calc
    _ = (α_ M.A N.A P.A).hom ≫ i.f ▷ (N.A ⊗ P.A) ≫
        (α_ M.A A (N.A ⊗ P.A)).hom ≫ M.A ◁ ((α_ A N.A P.A).inv ≫
          N.action.braidedLeftAction ▷ P.A ≫ f) ≫ M.A ◁ t ≫ (ρ_ M.A).hom := by monoidal
    _ = (α_ M.A N.A P.A).hom ≫ i.f ▷ (N.A ⊗ P.A) ≫ (M.A ⊗ A) ◁ f ≫
        (α_ M.A A A).hom ≫ M.A ◁ μ[A] ≫ M.A ◁ t ≫ (ρ_ M.A).hom := by
      rw [hf]
      monoidal
    _ = _ := by erw [← whisker_exchange_assoc i.f f, ← reassoc_of% lin, hi, Category.comp_id]

end RightModules
namespace LocalModules
open RightModules Functor.LaxMonoidal
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {A : C} [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  (M N P : LocalModules A)

/-- The ambient pairing `N ⊗ P ⟶ A` is left-linear in the first variable. -/
theorem form_linear (v : N ⊗ P ⟶ 𝟙_ (LocalModules A)) :
    N.obj.action.braidedLeftAction ▷ P.obj.A ≫ μ (forget A) N P ≫ (forget A).map v =
      (α_ _ _ _).hom ≫ A ◁ (μ (forget A) N P ≫ (forget A).map v) ≫ MonObj.mul (X := A) := by
  have h (W : LocalModules A) : μ (forget A) (𝟙_ (LocalModules A)) W ≫ (forget A).map (λ_ W).hom =
      W.obj.action.braidedLeftAction := by
    rw [forget_tensorator]
    exact quotient_leftUnitor W.obj
  have unit : μ (forget A) (𝟙_ (LocalModules A)) (𝟙_ (LocalModules A)) ≫
      (forget A).map (λ_ (𝟙_ (LocalModules A))).hom = MonObj.mul (X := A) :=
    (h _).trans (IsCommMonObj.mul_comm A)
  have z := lax_form_linear (forget A) v
  rw [unit,h] at z
  exact z

/-- Contracting after splitting the tensorator agrees with the module contraction. -/
theorem tensorSection_contraction (t : A ⟶ 𝟙_ C)
    (i : M.obj ⟶ (rightModuleMonad A).free.obj M.obj.A)
    (hi : i.f ≫ M.obj.A ◁ t ≫ (ρ_ M.obj.A).hom = 𝟙 M.obj.A)
    (v : N ⊗ P ⟶ 𝟙_ (LocalModules A)) :
    tensorSection M.obj N.obj i ▷ P.obj.A ≫ (α_ _ _ _).hom ≫
      M.obj.A ◁ (μ (forget A) N P ≫ (forget A).map v ≫ t) ≫ (ρ_ M.obj.A).hom =
      μ (forget A) (M ⊗ N) P ≫ (forget A).map ((α_ M N P).hom ≫ M ◁ v ≫ (ρ_ M).hom) := by
  apply (cancel_epi (tensorQuotient M.obj N.obj ▷ P.obj.A)).mp
  rw [← comp_whiskerRight_assoc, quotient_section]
  have h := balancedProjector_contraction M.obj N.obj P.obj t i hi
    (μ (forget A) N P ≫ (forget A).map v) (form_linear N P v)
  rw [Category.assoc (μ (forget A) N P)] at h
  rw [h]
  have r : μ (forget A) M (𝟙_ (LocalModules A)) ≫ (forget A).map (ρ_ M).hom = M.obj.a := by
    rw [forget_tensorator]
    exact quotient_rightUnitor A M.obj
  rw [← forget_tensorator, Functor.map_comp, Functor.map_comp]
  erw [associativity_assoc (forget A) M N P, ← μ_natural_right_assoc, r, whiskerLeft_comp, Category.assoc]
  rfl

end LocalModules
end CatLib
