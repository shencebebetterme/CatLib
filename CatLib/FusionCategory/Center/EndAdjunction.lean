/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.EndHalfBraiding
public import CatLib.TensorCategory.Center.EndAdjunction

/-! # Central induction from the universal end

The crossing evaluation and the half-braiding hexagon make the canonical lift a
central morphism. Pairing lifts with evaluation at the unit gives the adjunction.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib
namespace CatLib.FusionCenter

variable (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
    [MonoidalPreadditive C] [IsMultifusionCategory k C] [Fintype (SimpleClass C)]
set_option backward.isDefEq.respectTransparency false

section Lift
variable {V : C} (b : HalfBraiding (inductionEnd V))
    (det : DetectsTensorEnd (endEvaluation k V))
    (hc : CrossingEvaluation (endEvaluation k V) b.β)

/-- The lift evaluated on any tensor factor is the given central crossing followed by f. -/
theorem endLift_evaluation (Z : Center C) (f : Z.1 ⟶ V) (T : C) :
    endLift k Z f ▷ T ≫ (endEvaluation k V).app T = (Z.2.β T).hom ≫ T ◁ f :=
  CentralEnd.endLift_evaluation (endPresentation k) Z f T

include det hc in
/-- The hexagon on Z makes the canonical end lift intertwine its half-braiding with b. -/
theorem endLift_comm (Z : Center C) (f : Z.1 ⟶ V) (T : C) :
    endLift k Z f ▷ T ≫ (b.β T).hom = (Z.2.β T).hom ≫ T ◁ endLift k Z f :=
  CentralEnd.endLift_comm (endPresentation k) b det hc Z f T

include hc in
/-- The crossing at the tensor unit recovers every evaluation from the counit. -/
theorem crossing_endCounit (T : C) :
    (b.β T).hom ≫ T ◁ endCounit k V = (endEvaluation k V).app T :=
  CentralEnd.crossing_endCounit (endPresentation k) b hc T

include hc in
/-- Lifting the counit of the central end gives its identity. -/
theorem endLift_self_counit :
    endLift k (⟨inductionEnd V, b⟩ : Center C) (endCounit k V) = 𝟙 _ :=
  CentralEnd.endLift_self_counit (endPresentation k) b hc

/-- The universal central lift. -/
def centralEndLift (Z : Center C) (f : Z.1 ⟶ V) : Z ⟶ (⟨inductionEnd V, b⟩ : Center C) :=
  CentralEnd.centralEndLift (endPresentation k) b det hc Z f

/-- The central end represents maps from the underlying object to V. -/
def centralEndHomEquiv (Z : Center C) :
    ((Center.forget C).obj Z ⟶ V) ≃ (Z ⟶ (⟨inductionEnd V, b⟩ : Center C)) :=
  CentralEnd.centralEndHomEquiv (endPresentation k) b det hc Z

include det hc in
/-- Every right adjoint to central forgetting has the same underlying induction end,
via the canonical comparison defined by its counit. -/
theorem isIso_inductionComparison {I : C ⥤ Center C} (adj : Center.forget C ⊣ I) :
    IsIso (inductionComparison k adj V) :=
  CentralEnd.isIso_inductionComparison (endPresentation k) b det hc adj

end Lift

/-- The objects furnished by the universal end assemble into a right adjoint. -/
def centralInductionAdjunction (b : ∀ V : C, HalfBraiding (inductionEnd V))
    (det : ∀ V : C, DetectsTensorEnd (endEvaluation k V))
    (hc : ∀ V : C, CrossingEvaluation (endEvaluation k V) (b V).β) :
    Σ I : C ⥤ Center C, Center.forget C ⊣ I :=
  CentralEnd.centralInductionAdjunction (endPresentation k) b det hc

end CatLib.FusionCenter
