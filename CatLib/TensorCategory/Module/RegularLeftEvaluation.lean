/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:51:37 +08:00
-/
module

public import CatLib.TensorCategory.Module.RegularReassociation
public import CatLib.TensorCategory.Module.ModuleEquivalence

/-!
# The left action on the regular evaluation comparison

For a regular pairing the tensor comparison of evaluation at the unit
is left linear. This uses interchange of the outer lineators and left
linearity of the reassociation at the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor.OuterActions
open CategoryTheory MonoidalCategory Functor.LaxLeftLinear
open scoped MonoidalLeftAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [MonoidalCategory C]
    {T : BalancedBifunctor C C C C} (r : T.OuterActions C C)
    (a : T.tripleLeft T ≅ T.tripleRight T)
local notation "E" => T.atUnit
local infixr:68 " ⋆ " => fun X Y => T.toFunctor.obj (X,Y)

@[reassoc] theorem evaluation_left (W X Y : C) :
    (α_ W ((E).obj X) Y).inv ≫ (r.leftIso W X (𝟙_ C)).hom ▷ Y ≫
      (r.evaluation (W ⊗ X) Y).hom =
    W ◁ (r.evaluation X Y).hom ≫ (r.leftIso W X Y).hom := by
  have h : (α_ W ((E).obj X) Y).inv ≫ (r.leftIso W X (𝟙_ C)).hom ▷ Y ≫
      (r.rightIso (W ⊗ X) (𝟙_ C) Y).hom =
    W ◁ (r.rightIso X (𝟙_ C) Y).hom ≫ (r.leftIso W X ((𝟙_ C) ⊗ Y)).hom :=
    r.interchange W X (𝟙_ C) Y
  have g : W ◁ (T.second X).map (λ_ Y).hom ≫ (r.leftIso W X Y).hom =
      (r.leftIso W X ((𝟙_ C) ⊗ Y)).hom ≫ (T.second (W ⊗ X)).map (λ_ Y).hom :=
    r.left_naturality W X (λ_ Y).hom
  simp only [evaluation,Iso.trans_hom,Functor.mapIso_hom,whiskerLeft_comp,Category.assoc,
    g]
  erw [reassoc_of% h]

@[reassoc] theorem evaluationTensor_left (ha : IsReassociation r r r r a) (W X Y : C) :
    (α_ W ((E).obj X) ((E).obj Y)).inv ≫ (r.leftIso W X (𝟙_ C)).hom ▷ (E).obj Y ≫
      (r.evaluationTensor a (W ⊗ X) Y).hom =
    W ◁ (r.evaluationTensor a X Y).hom ≫ (r.leftIso W (X ⋆ Y) (𝟙_ C)).hom ≫
      (E).map (r.leftIso W X Y).hom := by
  apply (cancel_mono (a.hom.app (W ⊗ X,Y,𝟙_ C))).mp
  have h : (r.leftIso W (X ⋆ Y) (𝟙_ C)).hom ≫ (E).map (r.leftIso W X Y).hom ≫
      a.hom.app (W ⊗ X,Y,𝟙_ C) =
    W ◁ a.hom.app (X,Y,𝟙_ C) ≫ (r.leftIso W X ((E).obj Y)).hom :=
    ha.left W X Y (𝟙_ C)
  rw [Category.assoc,Category.assoc,r.evaluationTensor_α,Category.assoc,Category.assoc,h,
    ← whiskerLeft_comp_assoc,r.evaluationTensor_α,r.evaluation_left]


variable [T.atUnit.IsEquivalence]

/-- Evaluation is a left module equivalence, including its given lineator. -/
def leftModule : ModuleEquivalence C C C where
  toFunctor := E
  linear := r.leftLinear (𝟙_ C)

@[instance_reducible] def inverseLinear : (E).asEquivalence.inverse.LeftLinear C :=
  r.leftModule.inverse.linear

local notation "V" => T.atUnit.asEquivalence.inverse
local notation "ε" => T.atUnit.asEquivalence.counitIso.hom

theorem inverse_counit (X Y : C) :
    letI := r.inverseLinear
    (r.leftIso X ((V).obj Y) (𝟙_ C)).hom ≫ (E).map (μₗ (V) X Y) ≫ (ε).app (X ⊗ Y) =
      X ◁ (ε).app Y := by
  let := r.inverseLinear
  have w := r.leftModule.counitIso.hom.comm X Y
  exact (Category.assoc _ _ _).symm.trans (w.trans (Category.comp_id _))

variable (ha : IsReassociation r r r r a)
    (pa : (reassociation a).PentagonAt (𝟙_ C))
local notation "I" => TensorReassociation.Comparison.inverse
  (RightCompatible.comparison (r := r) (a := a) (fun X Y Z W => ha.right W X Y Z) pa)
  T.atUnit.asEquivalence.counitIso T.atUnit.asEquivalence.fullyFaithfulFunctor

@[reassoc] theorem inverse_tensor (W X Y : C) :
    letI := r.inverseLinear
    (r.leftIso W ((V).obj X) ((V).obj Y)).hom ≫ (T.first ((V).obj Y)).map (μₗ (V) W X) ≫
        ((I).μ (W ⊗ X) Y).hom =
      W ◁ ((I).μ X Y).hom ≫ μₗ (V) W (X ⊗ Y) ≫ (V).map (α_ W X Y).inv := by
  let := r.inverseLinear
  let b := RightCompatible.comparison (r := r) (a := a) (fun X Y Z W => ha.right W X Y Z) pa
  have m (X Y : C) : (r.evaluationTensor a ((V).obj X) ((V).obj Y)).hom ≫
      (E).map ((I).μ X Y).hom ≫ (ε).app (X ⊗ Y) = ((ε).app X ⊗ₘ (ε).app Y) :=
    b.inverseIso_eq _ _ X Y
  have n : (E).map ((V).map (α_ W X Y).inv) ≫ (ε).app ((W ⊗ X) ⊗ Y) =
    (ε).app (W ⊗ X ⊗ Y) ≫ (α_ W X Y).inv := (ε).naturality _
  have d : (r.evaluationTensor a (W ⊗ (V).obj X) ((V).obj Y)).hom ≫
      (E).map ((T.first ((V).obj Y)).map (μₗ (V) W X)) =
    (E).map (μₗ (V) W X) ▷ (E).obj ((V).obj Y) ≫
      (r.evaluationTensor a ((V).obj (W ⊗ X)) ((V).obj Y)).hom := by
    have t := r.evaluationTensor_natural a (μₗ (V) W X) (𝟙 ((V).obj Y))
    erw [(E).map_id,tensorHom_id] at t
    exact t.symm
  have l : W ◁ (E).map ((I).μ X Y).hom ≫
      (r.leftIso W ((V).obj (X ⊗ Y)) (𝟙_ C)).hom =
    (r.leftIso W (((V).obj X) ⋆ ((V).obj Y)) (𝟙_ C)).hom ≫ (E).map (W ◁ ((I).μ X Y).hom) := by
    let := r.leftLinear (𝟙_ C)
    exact μₗ_naturality_right (T.first (𝟙_ C)) W ((I).μ X Y).hom
  apply (E).map_injective
  apply (cancel_mono ((ε).app ((W ⊗ X) ⊗ Y))).mp
  apply (cancel_epi (r.leftIso W (((V).obj X) ⋆ ((V).obj Y)) (𝟙_ C)).hom).mp
  apply (cancel_epi (W ◁ (r.evaluationTensor a ((V).obj X) ((V).obj Y)).hom)).mp
  simp only [(E).map_comp,Category.assoc]
  erw [← r.evaluationTensor_left_assoc a ha,reassoc_of% d,m,← reassoc_of% l,
    n,reassoc_of% r.inverse_counit,← whiskerLeft_comp_assoc,← whiskerLeft_comp_assoc,Category.assoc,m]
  have g := associator_inv_naturality (𝟙 W) ((ε).app X) ((ε).app Y)
  rw [id_tensorHom,id_tensorHom] at g
  erw [g,tensorHom_def,tensorHom_def,← comp_whiskerRight_assoc,← comp_whiskerRight_assoc,
    Category.assoc,r.inverse_counit]
  rfl

end CatLib.BalancedBifunctor.OuterActions
