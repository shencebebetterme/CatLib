/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:27:37 +08:00
-/
module

public import CatLib.FusionCategory.CentralizerTest
public import CatLib.FusionCategory.MugerCentralizer
public import CatLib.FusionCategory.ModuleComponent
public import CatLib.TensorCategory.Module.TensorFunctorReconstruction

/-! # Normalized columns on centralizer components (EGNO 8.20.8) -/

@[expose] public section
noncomputable section
open CategoryTheory Limits MonoidalCategory BraidedCategory CatLib.FusionCenter CatLib.BraidedFusionTrace
namespace CatLib
set_option backward.isDefEq.respectTransparency false

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- A transparent final strand can be removed from the two hexagons. -/
theorem doubleBraiding_tensor_of_centralizes (X Z W : C) (h : Centralizes X W) :
    (doubleBraiding X (Z ⊗ W)).hom =
      (α_ X Z W).inv ≫ (doubleBraiding X Z).hom ▷ W ≫ (α_ X Z W).hom := by
  calc _ = (α_ X Z W).inv ≫ (β_ X Z).hom ▷ W ≫ (α_ Z X W).hom ≫
        Z ◁ (doubleBraiding X W).hom ≫ (α_ Z X W).inv ≫ (β_ Z X).hom ▷ W ≫ (α_ X Z W).hom := by
          dsimp only [doubleBraiding, Iso.trans_hom]
          rw [braiding_tensor_right_hom, braiding_tensor_left_hom]
          monoidal
       _ = _ := by rw [h, whiskerLeft_id]; dsimp only [doubleBraiding, Iso.trans_hom]; monoidal

end

namespace BraidedFusionTrace
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
    (ψ : 𝟭 C ≅ doubleDual C)

/-- For X centralizing W, the normalized columns at Z and at any simple quotient of W ⊗ Z
agree in row X. This is the one-step centralizer orbit relation. -/
theorem normalizedS_eq_of_centralizing_quotient (X Y Z W : C) [Simple X] [Simple Y] [Simple Z]
    (c : Centralizes X W) (f : W ⊗ Z ⟶ Y) (hf : f ≠ 0) :
    normalizedS k ψ X Y = normalizedS k ψ X Z := by
  let p : Z ⊗ W ⟶ Y := (β_ Z W).hom ≫ f
  have hp : p ≠ 0 := fun z => hf ((cancel_epi (β_ Z W).hom).mp (by rw [comp_zero]; exact z))
  have nat := (negativeLoop k ψ X).naturality p
  change p ≫ (negativeLoop k ψ X).app Y = (negativeLoop k ψ X).app (Z ⊗ W) ≫ p at nat
  rw [negativeLoop_simple] at nat
  have hz : (negativeLoop k ψ X).app (Z ⊗ W) = (negativeLoop k ψ X).app Z ▷ W := by
    change partialTraceLeft _ _ (doubleBraiding X (Z ⊗ W)).hom = _
    rw [doubleBraiding_tensor_of_centralizes X Z W c]
    exact partialTraceLeft_whiskerRight _ _ _ _
  rw [hz, negativeLoop_simple, MonoidalLinear.smul_whiskerRight, id_whiskerRight Z W,
    Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp p] at nat
  exact mul_left_cancel₀ (leftDim_ne_zero k ψ X) (smul_left_injective k hp nat)

end BraidedFusionTrace

namespace ClosedSimpleClasses
open scoped MonoidalLeftAction
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
variable (S : ClosedSimpleClasses k C) [Fintype (SimpleClass C)]
local notation "D" => centralizerClasses k S.property
local instance : MonoidalLeftAction (D).Category C := TensorFunctor.leftAction (D).property.ι

/-- The orbit formula at any supported simple, including a chosen dual representative. -/
theorem normalizedS_eq_on_component_of_supported (ψ : 𝟭 C ≅ doubleDual C) (y z : SimpleClass C)
    (h : y ∈ simpleActionOrbit (D).Category z) {X : C} [Simple X] (hx : S.property X) :
    normalizedS k ψ X y.rep = normalizedS k ψ X z.rep := by
  obtain ⟨W, f, hf⟩ := h
  change W.obj ⊗ z.rep ⟶ y.rep at f
  have w := Eq.mp (congrFun (centralizerClasses_property k S.property) W.obj) W.property
  have ne : f ≠ 0 := by
    intro hz
    exact id_nonzero y.rep ((cancel_epi f).mp (by simp [hz]))
  exact normalizedS_eq_of_centralizing_quotient ψ _ _ _ W.obj ((w X hx).symm) f ne

/-- Two simple labels in the same centralizer component agree on every row indexed by S. -/
theorem normalizedS_eq_on_component (ψ : 𝟭 C ≅ doubleDual C) (y z : SimpleClass C)
    (h : y ∈ simpleActionOrbit (D).Category z) (x : S.Label) :
    normalizedS k ψ x.val.rep y.rep = normalizedS k ψ x.val.rep z.rep :=
  S.normalizedS_eq_on_component_of_supported ψ y z h ((S.simple_rep x.val).mpr x.property)

end ClosedSimpleClasses
end CatLib
