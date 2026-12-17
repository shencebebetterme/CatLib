/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:45:17 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.ReassociationFunctor
public import CatLib.TensorCategory.Module.BalancedTriple

/-!
# Evaluation of a right-linear product at the unit

Write `x ⋆ y` for a second product on a monoidal category `B`, with right
lineators `(x ⋆ y) ⊗ z ≅ x ⋆ (y ⊗ z)`. If its reassociation is right-linear,
the functor `E(x) = x ⋆ 𝟙` carries a tensor comparison to `B`. Associativity
of this comparison only uses the pentagon with final argument `𝟙`.

For a relative Deligne product of two regular bimodules, `E` is an
equivalence by the representing property. See Etingof, Nikshych and
Ostrik, *Fusion categories and homotopy theory*, §§3 and 8.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory Functor.LaxRightLinear
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- A product `M × M ⥤ M` with a comparison on triples determines a
reassociation on the carrier of any bimodule. -/
def reassociation {M : Type*} [Category* M] [MonoidalRightAction C M] [MonoidalLeftAction C M]
    {T : BalancedBifunctor C M M M} (a : T.tripleLeft T ≅ T.tripleRight T) :
    TensorReassociation M where
  tensor X Y := T.toFunctor.obj (X,Y)
  map f g := T.toFunctor.map (f ×ₘ g)
  map_id X Y := T.toFunctor.map_id (X,Y)
  map_comp f g p q := (T.toFunctor.map_comp (f ×ₘ g) (p ×ₘ q)).symm
  α X Y Z := a.hom.app (X,Y,Z)
  naturality f g h := a.hom.naturality (f ×ₘ g ×ₘ h)

namespace OuterActions
variable {T : BalancedBifunctor C C C C} (r : T.OuterActions C C)
    (a : T.tripleLeft T ≅ T.tripleRight T)

local infixr:70 " ⋆ " => fun X Y => T.toFunctor.obj (X,Y)

/-- The comparison `E(X) ⊗ Y ≅ X ⋆ Y` from the right lineator and `λ_Y`. -/
def evaluation (X Y : C) : T.atUnit.obj X ⊗ Y ≅ X ⋆ Y :=
  r.rightIso X (𝟙_ C) Y ≪≫ (T.second X).mapIso (λ_ Y)

@[reassoc] theorem evaluation_natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (T.atUnit.map f ⊗ₘ g) ≫ (r.evaluation X' Y').hom =
      (r.evaluation X Y).hom ≫ T.toFunctor.map (f ×ₘ g) := by
  let := r.rightLinear X'
  have h : T.atUnit.map f ▷ Y ≫ (r.rightIso X' (𝟙_ C) Y).hom =
      (r.rightIso X (𝟙_ C) Y).hom ≫ (T.first ((𝟙_ C) ⊗ Y)).map f :=
    r.right_naturality f _ _
  have k : T.atUnit.obj X' ◁ g ≫ (r.rightIso X' (𝟙_ C) Y').hom =
      (r.rightIso X' (𝟙_ C) Y).hom ≫ (T.second X').map ((𝟙_ C) ◁ g) :=
    μᵣ_naturality_right (T.second X') _ g
  simp only [evaluation, Iso.trans_hom, Functor.mapIso_hom, tensorHom_def, Category.assoc]
  erw [reassoc_of% k, reassoc_of% h, ← (T.second X').map_comp, leftUnitor_naturality]
  change _ ≫ T.toFunctor.map (f ×ₘ 𝟙 _) ≫ T.toFunctor.map (𝟙 X' ×ₘ _) =
    _ ≫ T.toFunctor.map (𝟙 X ×ₘ _) ≫ _
  simp [← T.toFunctor.map_comp]

@[reassoc] theorem evaluation_right (X Y Z : C) :
    (r.evaluation X Y).hom ▷ Z ≫ (r.rightIso X Y Z).hom =
      (α_ (T.atUnit.obj X) Y Z).hom ≫ (r.evaluation X (Y ⊗ Z)).hom := by
  let := r.rightLinear X
  have n : (T.second X).map (λ_ Y).hom ▷ Z ≫ (r.rightIso X Y Z).hom =
      (r.rightIso X ((𝟙_ C) ⊗ Y) Z).hom ≫ (T.second X).map ((λ_ Y).hom ▷ Z) :=
    μᵣ_naturality_left (T.second X) (λ_ Y).hom Z
  have h : (r.rightIso X (𝟙_ C) Y).hom ▷ Z ≫ (r.rightIso X ((𝟙_ C) ⊗ Y) Z).hom ≫
        (T.second X).map (α_ (𝟙_ C) Y Z).hom =
      (α_ (T.atUnit.obj X) Y Z).hom ≫ (r.rightIso X (𝟙_ C) (Y ⊗ Z)).hom :=
    μᵣ_associativity_inv (T.second X) (𝟙_ C) Y Z
  simp only [evaluation, Iso.trans_hom, Functor.mapIso_hom, comp_whiskerRight, Category.assoc]
  erw [n, ← reassoc_of% h, ← (T.second X).map_comp, leftUnitor_tensor_hom'', tensorHom_id]

/-- The map `E(X) ⊗ E(Y) ≅ E(X ⋆ Y)` is evaluation followed by the inverse
of the given reassociation at the unit. -/
def evaluationTensor (X Y : C) : T.atUnit.obj X ⊗ T.atUnit.obj Y ≅ T.atUnit.obj (X ⋆ Y) :=
  r.evaluation X (T.atUnit.obj Y) ≪≫ (a.app (X,Y,𝟙_ C)).symm

/-- The tensorator undoes the reassociation at `𝟙`. -/
@[reassoc] theorem evaluationTensor_α (X Y : C) :
    (r.evaluationTensor a X Y).hom ≫ a.hom.app (X,Y,𝟙_ C) =
      (r.evaluation X (T.atUnit.obj Y)).hom := by
  simp [evaluationTensor]
  exact Category.comp_id _

@[reassoc] theorem evaluationTensor_natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (T.atUnit.map f ⊗ₘ T.atUnit.map g) ≫ (r.evaluationTensor a X' Y').hom =
      (r.evaluationTensor a X Y).hom ≫ T.atUnit.map (T.toFunctor.map (f ×ₘ g)) := by
  apply (cancel_mono (a.hom.app (X',Y',𝟙_ C))).mp
  have n : T.atUnit.map (T.toFunctor.map (f ×ₘ g)) ≫ a.hom.app (X',Y',𝟙_ C) =
      a.hom.app (X,Y,𝟙_ C) ≫ T.toFunctor.map (f ×ₘ T.atUnit.map g) :=
    a.hom.naturality (f ×ₘ g ×ₘ 𝟙 _)
  rw [Category.assoc, Category.assoc, n, evaluationTensor_α, evaluationTensor_α_assoc,
    evaluation_natural]
  rfl

/-- Compatibility with the outer right action. Only the last variable
carries the regular action. -/
def RightCompatible : Prop :=
  ∀ X Y Z W : C, (r.rightIso (X ⋆ Y) Z W).hom ≫ a.hom.app (X,Y,Z ⊗ W) =
    a.hom.app (X,Y,Z) ▷ W ≫ (r.rightIso X (Y ⋆ Z) W).hom ≫
      (T.second X).map (r.rightIso Y Z W).hom

variable {r a} (h : r.RightCompatible a)
include h

@[reassoc] theorem RightCompatible.assoc (X Y Z : C) :
    (r.evaluationTensor a X Y).hom ▷ Z ≫ (r.evaluation (X ⋆ Y) Z).hom ≫
      a.hom.app (X,Y,Z) =
    (α_ (T.atUnit.obj X) (T.atUnit.obj Y) Z).hom ≫
      (r.evaluation X (T.atUnit.obj Y ⊗ Z)).hom ≫ (T.second X).map (r.evaluation Y Z).hom := by
  have n : (T.second (X ⋆ Y)).map (λ_ Z).hom ≫ a.hom.app (X,Y,Z) =
      a.hom.app (X,Y,(𝟙_ C) ⊗ Z) ≫ (T.second X).map ((T.second Y).map (λ_ Z).hom) :=
    (reassociation a).naturality_last X Y (λ_ Z).hom
  have t := congrArg (· ▷ Z) (r.evaluationTensor_α a X Y)
  rw [comp_whiskerRight] at t
  have e := r.evaluation_right X (T.atUnit.obj Y) Z
  erw [← reassoc_of% e]
  conv_lhs => unfold evaluation; simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  erw [n, reassoc_of% (h X Y (𝟙_ C) Z), reassoc_of% t]
  simp only [evaluation, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp]
  rfl

/-- The pentagon at the original unit implies the associativity of `E`. -/
def RightCompatible.comparison (pent : (reassociation a).PentagonAt (𝟙_ C)) :
    (reassociation a).Comparison (TensorReassociation.ofMonoidal C) T.atUnit where
  μ := r.evaluationTensor a
  natural := r.evaluationTensor_natural a
  assoc X Y Z := by
    change ((r.evaluationTensor a X Y).hom ⊗ₘ 𝟙 (T.atUnit.obj Z)) ≫
      (r.evaluationTensor a (X ⋆ Y) Z).hom ≫ T.atUnit.map (a.hom.app (X,Y,Z)) =
        (α_ (T.atUnit.obj X) (T.atUnit.obj Y) (T.atUnit.obj Z)).hom ≫
          (𝟙 _ ⊗ₘ (r.evaluationTensor a Y Z).hom) ≫ (r.evaluationTensor a X (Y ⋆ Z)).hom
    have p : T.atUnit.map (a.hom.app (X,Y,Z)) ≫ a.hom.app (X,Y ⋆ Z,𝟙_ C) ≫
        (T.second X).map (a.hom.app (Y,Z,𝟙_ C)) =
      a.hom.app (X ⋆ Y,Z,𝟙_ C) ≫ a.hom.app (X,Y,T.atUnit.obj Z) := pent X Y Z
    apply (cancel_mono (a.hom.app (X,Y ⋆ Z,𝟙_ C) ≫ (T.second X).map (a.hom.app (Y,Z,𝟙_ C)))).mp
    have e := r.evaluation_natural (𝟙 X) (r.evaluationTensor a Y Z).hom
    erw [T.atUnit.map_id] at e
    erw [tensorHom_id]
    simp only [Category.assoc, p, evaluationTensor_α_assoc]
    erw [reassoc_of% e, ← (T.second X).map_comp, evaluationTensor_α]
    exact h.assoc X Y (T.atUnit.obj Z)

end OuterActions
end CatLib.BalancedBifunctor

namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory MonoidalCategory MonoidalRightAction
open scoped MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type*} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] {M P : Type u} [Category.{v} M] [Category.{v} P]
    [MonoidalRightAction C M] [Abelian M] [Linear k M] [Abelian P] [Linear k P]
    (T : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M) (N := C) (P := P) k)

/-- For any model of `M ⊠_C C`, the functor `m ↦ T(m,𝟙)` is an equivalence. -/
theorem atUnit_isEquivalence
    (h : rightExactBilinear k M C M (BalancedBifunctor.regularTensor C M).toFunctor) :
    T.tensor.obj.atUnit.IsEquivalence := by
  let S : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M) (N := C) (P := M) k :=
    regularRight k C M h
  let F := (S.comparison T).functor
  let e : S.tensor.obj.toFunctor ⋙ F ≅ T.tensor.obj.toFunctor :=
    BalancedBifunctor.forget.mapIso (S.comparisonTensorIso T)
  let t : F ≅ T.tensor.obj.atUnit :=
    NatIso.ofComponents (fun m => F.mapIso (ρᵣ[C] m).symm ≪≫ e.app (m,𝟙_ C)) (by
      intro m n f
      have q : F.map (f ⊙ᵣₘ 𝟙 (𝟙_ C)) ≫ e.hom.app (n,𝟙_ C) =
          e.hom.app (m,𝟙_ C) ≫ T.tensor.obj.atUnit.map f :=
        e.hom.naturality (f ×ₘ 𝟙 _)
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom, Category.assoc]
      erw [← q, ← F.map_comp_assoc, ← F.map_comp_assoc, actionHom_id]
      simp)
  exact Functor.isEquivalence_of_iso t

end CatLib.RelativeDeligneTensorProduct
