/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:26:31 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.FunctionAlgebra
public import CatLib.TensorCategory.Module.RelativeCenterAdjoint

/-! # Central structure on the regular function algebra

Induction applied to the relative central unit supplies a canonical
half-braiding on `Ind 𝟙`. After forgetting equivariance, this half-braiding
passes each delta function through every test object by the unitors. The
same holds for the coordinate projections.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory Limits CategoricalGroupAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {G : Type*} [Group G] [Finite G] (C : Type*) [Category* C] [CategoricalGroupAction G C]
  [Abelian C] [MonoidalCategory C] [MonoidalGroupAction G C] [RigidCategory C]

local notation "A" => regularAlgebra G C
local notation "U" => forget G C
local notation "E" => EquivariantObject G C
local notation "𝟭ₑ" => (𝟙_ (EquivariantObject G C))

/-- The lift of `Ind 𝟙` to `Z(Cᴳ)` by the two projection formulas. -/
def regularCentral (G C : Type*) [Group G] [Finite G] [Category* C]
    [CategoricalGroupAction G C] [Abelian C] [MonoidalCategory C] [MonoidalGroupAction G C]
    [RigidCategory C] : Center (EquivariantObject G C) :=
  RelativeCenter.adjointObj (inductionAdjunction G C) (𝟙_ (RelativeCenter (forget G C)))

local notation "R" => regularCentral G C

/-- The crossing of an induced unit on the identity summand is the unit crossing. -/
theorem regularCrossing_identity (Y : E) :
    inductionι G (𝟙_ C) ▷ Y.obj ≫ (((R).2.β Y).hom).hom =
      ((λ_ Y.obj).hom ≫ (ρ_ Y.obj).inv) ≫ Y.obj ◁ inductionι G (𝟙_ C) := by
  have h := RelativeCenter.unit_adjointCrossing (inductionAdjunction G C)
    (𝟙_ (RelativeCenter (U))) Y
  rw [induction_unit, RelativeHalfBraiding.mapCrossing_hom] at h
  change inductionι G (𝟙_ C) ▷ Y.obj ≫ 𝟙 _ ≫ (((R).2.β Y).hom).hom ≫ 𝟙 _ = _ at h
  rw [Category.id_comp, Category.comp_id] at h
  exact h

/-- Each delta function has the unit crossing, `β(δ_g ⊗ y) = y ⊗ δ_g`. -/
@[reassoc] theorem regularDelta_crossing (Y : E) (g : G) :
    regularDelta C g ▷ Y.obj ≫ (((R).2.β Y).hom).hom =
      ((λ_ Y.obj).hom ≫ (ρ_ Y.obj).inv) ≫ Y.obj ◁ regularDelta C g := by
  let s : (𝟭ₑ) ⊗ Y ⟶ Y ⊗ (𝟭ₑ) := (λ_ Y).hom ≫ (ρ_ Y).inv
  have h : inductionι G (𝟙_ C) ▷ Y.obj ≫ (((R).2.β Y).hom).hom =
      s.hom ≫ Y.obj ◁ inductionι G (𝟙_ C) := regularCrossing_identity C Y
  have e := congrArg (translate g ((𝟭ₑ) ⊗ Y) (Y ⊗ (A).X)) h
  erw [translate_comp g _ ((A).X ⊗ Y), translate_comp g _ (Y ⊗ (𝟭ₑ)),
    translate_right g (𝟭ₑ) (A).X Y, translate_left g Y (𝟭ₑ) (A).X, translate_hom g s,
    translate_hom g ((R).2.β Y).hom] at e
  exact e

/-- Tensoring on the right preserves the joint epimorphy of the delta functions. -/
theorem regularDelta_ext (Y : C) {Z : C} {p q : (A).X.obj ⊗ Y ⟶ Z}
    (h : ∀ g : G, regularDelta C g ▷ Y ≫ p = regularDelta C g ▷ Y ≫ q) : p = q := by
  let := (tensorRightAdjunction Y Yᘁ).isLeftAdjoint
  apply (isColimitOfPreserves (tensorRight Y) (biproduct.isColimit (orbit G (𝟙_ C)))).hom_ext
  rintro ⟨g⟩
  have e := h g
  rw [regularDelta_eq, comp_whiskerRight, Category.assoc, Category.assoc] at e
  exact (cancel_epi (Functor.LaxMonoidal.ε (act C g) ▷ Y)).mp e

/-- Tensoring on the left preserves the joint monicity of the evaluations. -/
theorem regularEval_ext (Y : C) {Z : C} {p q : Z ⟶ Y ⊗ (A).X.obj}
    (h : ∀ g : G, p ≫ Y ◁ regularEval C g = q ≫ Y ◁ regularEval C g) : p = q := by
  let := (tensorLeftAdjunction Y Yᘁ).isRightAdjoint
  apply (isLimitOfPreserves (tensorLeft Y) (biproduct.isLimit (orbit G (𝟙_ C)))).hom_ext
  rintro ⟨g⟩
  have e := h g
  rw [regularEval_eq, whiskerLeft_comp, ← Category.assoc, ← Category.assoc] at e
  exact (cancel_mono (Y ◁ Functor.OplaxMonoidal.η (act C g))).mp e

variable [MonoidalPreadditive C]

/-- Each evaluation has the unit crossing, `(1 ⊗ ev_g) β = σ (ev_g ⊗ 1)`. -/
@[reassoc] theorem crossing_regularEval (Y : E) (g : G) :
    (((R).2.β Y).hom).hom ≫ Y.obj ◁ regularEval C g =
      regularEval C g ▷ Y.obj ≫ (λ_ Y.obj).hom ≫ (ρ_ Y.obj).inv := by
  apply regularDelta_ext C Y.obj
  intro h
  rw [regularDelta_crossing_assoc, ← whiskerLeft_comp,
    ← Category.assoc (regularDelta C h ▷ Y.obj), ← comp_whiskerRight]
  by_cases ne : h = g
  · subst h
    rw [regularDelta_eval, whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp]
  · rw [regularDelta_eval_ne C ne, MonoidalPreadditive.whiskerLeft_zero,
      MonoidalPreadditive.zero_whiskerRight, comp_zero, zero_comp, comp_zero]

end CatLib.EquivariantObject
