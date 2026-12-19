/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:31:54 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.AdjointPeriod
public import CatLib.TensorCategory.Distinguished.RadfordUnitComparison

/-! # A single adjoint strand and endomorphisms of the identity -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped MonoidalCategory
set_option maxHeartbeats 650000
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
open Radford
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

open CentralEnd
variable {I : C ⥤ Center C} (a : Center.forget C ⊣ I)

/-- The n=1 mate correspondence on the actual adjoint invariant space. -/
def actionEquiv (P : Presentation C) :
    (𝟙_ C ⟶ (adjoint a).obj) ≃ (𝟭 C ⟶ 𝟭 C) := by
  let := inductionComparison_isIso P a (𝟙_ C)
  exact ((Iso.homCongr (Iso.refl (𝟙_ C)) (asIso (inductionComparison P a (𝟙_ C)))).trans
    (P.homEquiv _ _)).trans (Iso.homCongr (MonoidalCategory.leftUnitorNatIso C)
      (MonoidalCategory.rightUnitorNatIso C))

def evaluateStrand (V : PivotalPair C) (b : HalfBraiding V.obj)
    (g : V ⟶ 𝟙_ (PivotalPair C)) (f : 𝟙_ C ⟶ V.obj) (T : C) : T ⟶ T :=
  (λ_ T).inv ≫ f ▷ T ≫ (b.β T).hom ≫ T ◁ g.1 ≫ (ρ_ T).hom

def adjointCounit : adjoint a ⟶ 𝟙_ (PivotalPair C) :=
  (coinduceEquiv a (coinduce a (𝟙_ (PivotalPair C))) (𝟙_ (PivotalPair C))).symm (𝟙 _)

theorem actionEquiv_apply (P : Presentation C) (f : 𝟙_ C ⟶ (adjoint a).obj) (T : C) :
    (actionEquiv a P f).app T =
      evaluateStrand (adjoint a) (I.obj (𝟙_ C)).2 (adjointCounit a) f T := by
  change (λ_ T).inv ≫
    (P.homEquiv _ _ (𝟙 _ ≫ f ≫ inductionComparison P a (𝟙_ C))).app T ≫ (ρ_ T).hom = _
  rw [id_comp,P.homEquiv_app,comp_whiskerRight,assoc,assoc]
  unfold inductionComparison
  rw [← assoc _ ((P.ev _).app T),endLift_evaluation,assoc]
  have eq : (adjointCounit a).1 = a.counit.app (𝟙_ C) := id_comp _
  unfold evaluateStrand
  rw [eq]

variable (V : PivotalPair C) (b : HalfBraiding V.obj)

private theorem cross_back (h : Crosses V b) (T : C) :
    V.lift.inv ▷ (doubleDual C).obj T ≫ (b.β ((doubleDual C).obj T)).hom =
      (doubleDualTensor V.obj T).hom ≫ (doubleDual C).map (b.β T).hom ≫
        (doubleDualTensor T V.obj).inv ≫ (doubleDual C).obj T ◁ V.lift.inv := by
  apply (cancel_epi (V.lift.hom ▷ (doubleDual C).obj T)).mp
  rw [← comp_whiskerRight_assoc,Iso.hom_inv_id,id_whiskerRight,id_comp,
    reassoc_of% h T]
  simp only [Iso.hom_inv_id_assoc,← whiskerLeft_comp,Iso.hom_inv_id,whiskerLeft_id,comp_id]

/-- The evaluation of the rotated vector at the double dual of a test object
is the double dual of its original evaluation. -/
theorem evaluate_turn (h : Crosses V b) (g : V ⟶ 𝟙_ (PivotalPair C))
    (f : 𝟙_ C ⟶ V.obj) (T : C) :
    evaluateStrand V b g (doubleDualUnit.hom ≫ (doubleDual C).map f ≫ V.lift.inv)
        ((doubleDual C).obj T) =
      (doubleDual C).map (evaluateStrand V b g f T) := by
  let D := doubleDual C
  let := (rightCoherent (C := C)).monoidal doubleDualUnit
  have u : ε D = doubleDualUnit.hom := by
    rw [rightCoherent.monoidal_ε,right_unit_eq]
  have e : V.lift.inv ≫ g.1 = D.map g.1 ≫ η D := by
    apply (cancel_epi V.lift.hom).mp
    have eg : g.1 ≫ ε D = V.lift.hom ≫ D.map g.1 := by rw [u]; exact g.2
    rw [Iso.hom_inv_id_assoc,← assoc,← eg,assoc,ε_η]
    exact (comp_id _).symm
  unfold evaluateStrand
  simp only [comp_whiskerRight,assoc]
  rw [← assoc (V.lift.inv ▷ _),cross_back V b h]
  simp only [assoc]
  rw [← whiskerLeft_comp_assoc,e]
  simp only [whiskerLeft_comp,assoc]
  simp only [(doubleDual C).map_comp]
  rw [← u]
  erw [μ_natural_left_assoc D f T,δ_natural_right_assoc D T g.1,
    Functor.OplaxMonoidal.right_unitality_hom,← assoc (ε D ▷ _),← assoc,
    left_unitality_inv]

end CatLib.FusionCenter.PivotalPair
