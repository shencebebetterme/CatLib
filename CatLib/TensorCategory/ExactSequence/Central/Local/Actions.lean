/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:11:41 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Local.Crossing

/-! # Locality and centrality of the action on a central module -/

@[expose] public section
noncomputable section
namespace CatLib.CentralLocal
open CategoryTheory Category MonoidalCategory Limits MonoidalEM TensorFunctor
variable {C : Type*} [Category* C] [MonoidalCategory C] [HasReflexiveCoequalizers C]
    [Polyad.TensorExact C] {M : C} [MonObj M] [CentralMonObj M]
    [IsMonoidalMonad (rightModuleMonad M)] [InvertibleStrength (rightModuleMonad M)]
local notation "T" => rightModuleMonad M
local notation "σ" => CentralMonObj.crossing M
attribute [local instance] exact_monad monoidal free MonoidalEM.forget adjunction projection left_iso right_iso
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

/-- The exchange of the two strengths is the given central crossing. -/
class Canonical (M : C) [MonObj M] [CentralMonObj M]
    [IsMonoidalMonad (rightModuleMonad M)] [InvertibleStrength (rightModuleMonad M)] : Prop where
  left (X Y : C) :
    ((rightModuleMonad M).η.app X ▷ (rightModuleMonad M).obj Y) ≫
      Functor.LaxMonoidal.μ (rightModuleMonad M).toFunctor X Y = (α_ X Y M).inv
  eq (X Y : C) : exchange (rightModuleMonad M) X Y =
    (α_ X M Y).hom ≫ X ◁ ((CentralMonObj.crossing M).β Y).hom

variable [Canonical M] (B : RightModules M) (A : Center (RightModules M))

theorem left_quotient :
    ((λ_ M).inv ▷ B.A) ≫ q ((T).free.obj (𝟙_ C)) B ≫ (leftUnit B).hom.f =
      ((σ).β B.A).hom ≫ B.a := by
  have e := exchange_q (𝟙_ C) B
  rw [Canonical.eq] at e
  rw [← e,assoc,assoc,assoc,leftUnit_eq]
  monoidal

theorem right_quotient :
    (B.A ◁ (λ_ M).inv) ≫ q B ((T).free.obj (𝟙_ C)) ≫ (rightUnit B).hom.f = B.a := by
  have w : ((σ).β (𝟙_ C)).hom = (ρ_ M).hom ≫ (λ_ M).inv :=
    FusionCenter.halfBraiding_unit ⟨M,(σ)⟩
  have e : B.A ◁ (λ_ M).inv = (ρ_ (B.A ⊗ M)).inv ≫ exchange (T) B.A (𝟙_ C) := by
    rw [Canonical.eq,w]
    monoidal
  rw [e,assoc,right_action_assoc,rightUnit_eq]
  change (ρ_ (B.A ⊗ M)).inv ≫ B.a ▷ (𝟙_ C) ≫ (ρ_ B.A).hom = _
  erw [rightUnitor_naturality,Iso.inv_hom_id_assoc]

theorem locality :
    ((inducedObj A).2.β M).hom ≫ ((σ).β A.1.A).hom ≫ A.1.a = A.1.a := by
  have w := FusionCenter.halfBraiding_unit A
  have u : (A.2.β ((T).free.obj (𝟙_ C))).hom.f ≫ (leftUnit A.1).hom.f =
      (rightUnit A.1).hom.f := by
    change (A.2.β (𝟙_ (RightModules M))).hom.f ≫ (λ_ A.1).hom.f = (ρ_ A.1).hom.f
    rw [← Monad.Algebra.comp_f,w,assoc,Iso.inv_hom_id,comp_id]
  rw [← left_quotient]
  erw [← HalfBraiding.naturality_assoc,← crossing_assoc A ((T).free.obj (𝟙_ C)),u,right_quotient A.1]


theorem central_action (X : C) :
    (A.1.a ▷ X) ≫ ((inducedObj A).2.β X).hom =
      (α_ A.1.A M X).hom ≫ A.1.A ◁ ((σ).β X).hom ≫ (α_ A.1.A X M).inv ≫
        ((inducedObj A).2.β X).hom ▷ M ≫ (α_ X A.1.A M).hom ≫ X ◁ A.1.a := by
  apply (cancel_mono (leftMap X A.1)).mp
  have qf : q ((T).free.obj X) A.1 = (α_ X M A.1.A).hom ≫
      X ◁ ((σ).β A.1.A).hom ≫ (X ◁ A.1.a) ≫ leftMap X A.1 := by
    erw [← exchange_q X A.1,Canonical.eq,assoc]
  have w : ((inducedObj A).2.β ((T).free.obj X).A).hom =
      (α_ A.1.A X M).inv ≫ ((inducedObj A).2.β X).hom ▷ M ≫ (α_ X A.1.A M).hom ≫
        X ◁ ((inducedObj A).2.β M).hom ≫ (α_ X M A.1.A).inv :=
    (inducedObj A).2.monoidal X M
  erw [assoc (A.1.a ▷ X),on_free,← assoc,← right_action,assoc,crossing,w,qf,
    Canonical.eq]
  simp only [assoc,Iso.inv_hom_id_assoc]
  erw [← whiskerLeft_comp_assoc,← whiskerLeft_comp_assoc,assoc ((inducedObj A).2.β M).hom,
    locality]

end CatLib.CentralLocal
