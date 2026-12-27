/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:53:51 +08:00
-/
module

public import CatLib.TensorCategory.Module.RegularLeftEvaluation

/-!
# Recognition of the neutral marking by translation of the unit

The tensor marking on the neutral piece is the action of the base on
the unit. We record the comparison and its binary coherence in terms
of the original pairing, before applying a homogeneous embedding.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalLeftAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {B M : Type*} [Category* B] [Category* M] [MonoidalCategory B]
    [MonoidalLeftAction B M] [MonoidalRightAction B M] [BimoduleCategory B B M]
    {T : BalancedBifunctor B M M M} (r : T.OuterActions B B)
    (V : B ⥤ M) (m : ∀ X Y, T.toFunctor.obj (V.obj X,V.obj Y) ≅ V.obj (X ⊗ Y))
local notation "U" => V.obj (𝟙_ B)

/-- Evaluation of the action at the unit identifies the marking. -/
structure UnitChart where
  iso : actionRight B (U) ≅ V
  tensor (X Y : B) :
    (r.leftIso X (U) (V.obj Y)).hom ≫ (T.first (V.obj Y)).map (iso.hom.app X) ≫ (m X Y).hom =
      X ⊴ₗ ((m (𝟙_ B) Y).hom ≫ V.map (λ_ Y).hom) ≫ X ⊴ₗ iso.inv.app Y ≫
        (αₗ X Y (U)).inv ≫ iso.hom.app (X ⊗ Y)

def UnitChart.ofLeftLinear [V.LeftLinear B]
    (natural : ∀ {X X'} (f : X ⟶ X') (Y),
      (T.first (V.obj Y)).map (V.map f) ≫ (m X' Y).hom =
        (m X Y).hom ≫ V.map (f ▷ Y))
    (tensor : ∀ W X Y : B,
      (r.leftIso W (V.obj X) (V.obj Y)).hom ≫ (T.first (V.obj Y)).map (μₗ V W X) ≫
        (m (W ⊗ X) Y).hom =
      W ⊴ₗ (m X Y).hom ≫ μₗ V W (X ⊗ Y) ≫ V.map (α_ W X Y).inv) :
    UnitChart r V m := by
  let e := ModuleFunctor.regularComparison (show ModuleFunctor B B M from { toFunctor := V })
  let i : actionRight B (U) ≅ V := ModuleFunctor.forget.mapIso e
  refine ⟨i,fun X Y => ?_⟩
  have d : (αₗ X Y (U)).inv ≫ i.hom.app (X ⊗ Y) = X ⊴ₗ i.hom.app Y ≫ μₗ V X Y :=
    e.hom.comm X Y
  have h : μₗ V X ((𝟙_ B) ⊗ Y) ≫ V.map (X ◁ (λ_ Y).hom) =
      X ⊴ₗ V.map (λ_ Y).hom ≫ μₗ V X Y :=
    (μₗ_naturality_right V X (λ_ Y).hom).symm
  have t : i.hom.app X = μₗ V X (𝟙_ B) ≫ V.map (ρ_ X).hom := rfl
  erw [t,Functor.map_comp,Category.assoc,natural,reassoc_of% tensor,← V.map_comp,
    ← triangle, Iso.inv_hom_id_assoc,h,d,← actionHomRight_comp_assoc X (i.inv.app Y),Iso.inv_hom_id_app,
    actionHomRight_id,Category.id_comp,actionHomRight_comp,Category.assoc]

variable {P : BalancedBifunctor B B B B} (p : P.OuterActions B B)
    (a : P.tripleLeft P ≅ P.tripleRight P)
    (ha : IsReassociation p p p p a) (pa : (reassociation a).PentagonAt (𝟙_ B))
    [P.atUnit.IsEquivalence]
local notation "I" => TensorReassociation.Comparison.inverse
  (OuterActions.RightCompatible.comparison (r := p) (a := a) (fun X Y Z W => ha.right W X Y Z) pa)
  P.atUnit.asEquivalence.counitIso P.atUnit.asEquivalence.fullyFaithfulFunctor

def OuterActions.unitChart : UnitChart p P.atUnit.asEquivalence.inverse (I).μ := by
  let := p.inverseLinear
  refine UnitChart.ofLeftLinear p _ _ ?_ (p.inverse_tensor a ha pa)
  intro X X' f Y
  have t := (I).natural_right f Y
  change _ = _ ≫ P.atUnit.asEquivalence.inverse.map (f ⊗ₘ 𝟙 Y) at t
  rw [tensorHom_id] at t
  exact t

end CatLib.BalancedBifunctor
