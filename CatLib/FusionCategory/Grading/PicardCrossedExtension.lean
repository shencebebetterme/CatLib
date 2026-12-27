/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:53:41 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardNeutralCrossing
public import CatLib.FusionCategory.Grading.PicardSectorObstruction
public import CatLib.FusionCategory.Grading.HomogeneousEnvelope

/-! # Braided crossed realizations of graded Picard multiplications

A faithful grading is graded tensor equivalent to a braided crossed category
if the left and right actions admit a neutral comparison with the two
hexagons. In particular this holds for a grading whose universal
multiplications are the sectors of a Picard-valued action.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedAutEquivClass PicardModule
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
universe u
variable {k H : Type u} [Field k] [IsAlgClosed k] [Group H]
  {C : Type (u+1)} [Category.{u} C]

namespace BraidedAutEquivClass.LiftClasses
variable [CharZero k] [BraidedFusionCategory k C] {G : Type (u+1)} [Group G]
    {ρ : G →* BraidedAutEquivClass k C} {nd : IsMugerNondegenerate C} {ι : H →* G}
    {x : LiftClasses ρ} {P : PicardMultiplication k H C}

theorem HasSectors.positiveCharge (s : HasSectors nd ι x P) : ∃ b : P.NeutralCharge, b.Positive := by
  let := PicardModule.monoidal k C nd
  obtain ⟨_,_,_,_,h⟩ := s
  exact h.positiveCharge

theorem HasSectors.neutralCharge (s : HasSectors nd ι x P) : Nonempty P.NeutralCharge :=
  ⟨s.positiveCharge.choose⟩

end BraidedAutEquivClass.LiftClasses

namespace FusionGrading
variable [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C H)
attribute [local instance] neutralFusionCategory

/-- A genuine braided crossed category with a linear graded tensor equivalence. -/
def HasCrossedModel : Prop :=
  ∃ (D : Type (u+1)) (_ : Category.{u} D) (_ : FusionCategory k D) (_ : Fintype (SimpleClass D))
    (δ : FusionGrading k D H) (_ : CategoricalGroupAction H D) (_ : TensorGroupAction k H D),
    δ.IsFaithful ∧ Nonempty (CrossedBraiding δ) ∧ Nonempty (δ.GradedEquivalence γ)

/-- The crossed model has a specified neutral braided category. -/
def HasMarkedCrossedModel (B : Type (u+1)) [Category.{u} B] [FusionCategory k B]
    [BraidedCategory B] : Prop :=
  ∃ (D : Type (u+1)) (_ : Category.{u} D) (_ : FusionCategory k D) (_ : Fintype (SimpleClass D))
    (δ : FusionGrading k D H) (_ : CategoricalGroupAction H D) (_ : TensorGroupAction k H D),
    δ.IsFaithful ∧ (∃ v : CrossedBraiding δ, letI := v.neutralBraided
      Nonempty (LinearBraidedEquivalence k B (δ.Component 1))) ∧ Nonempty (δ.GradedEquivalence γ)

variable [CharZero k] (hf : γ.IsFaithful)

include hf in
theorem hasMarkedCrossedModel_of_central {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    [BraidedCategory B] {b : ∀ W : γ.Component 1, HalfBraiding W.obj}
    (h : RelativeCenter.IsCentralInclusion b)
    (F : letI := h.braided; LinearBraidedEquivalence k B (γ.Component 1)) :
    γ.HasMarkedCrossedModel B := by
  obtain ⟨d,r,t,δ,a,v,faith,⟨p,⟨E⟩⟩,⟨m⟩,l,e,hg⟩ := γ.exists_marked_crossed_of_central hf h
  let := h.braided
  let := AdmitsFusion.withDuals k (RelativeCenter.oppositeSection b).FullSubcategory
  let := p.neutralBraided
  exact ⟨_,inferInstance,inferInstance,t,δ,a,v,faith,⟨p,⟨F.trans E.symm⟩⟩,⟨{
    equiv := (RelativeCenter.sectionForget b).asEquivalence
    additive := inferInstanceAs (RelativeCenter.sectionForget b).Additive
    linear := l
    monoidal := m
    preserves := fun g X => (hg g X).mp }⟩⟩

include hf in
theorem hasCrossedModel_of_central {b : ∀ W : γ.Component 1, HalfBraiding W.obj}
    (h : RelativeCenter.IsCentralInclusion b) : γ.HasCrossedModel := by
  let := h.braided
  obtain ⟨D,c,f,i,δ,a,v,q,⟨p,_⟩,e⟩ := γ.hasMarkedCrossedModel_of_central
    (B := γ.Component 1) hf h LinearBraidedEquivalence.refl
  exact ⟨D,c,f,i,δ,a,v,q,⟨p⟩,e⟩

theorem hasCrossedModel_of_charge (b : (γ.picardMultiplication hf).NeutralCharge) :
    γ.HasCrossedModel :=
  γ.hasCrossedModel_of_central hf (γ.crossingOfCharge hf b).central

/-- Agreement of the sector products of a lift with those of an actual
grading suffices to furnish the grading with a braided crossed model. -/
theorem hasCrossedModel_of_sectors [BraidedCategory (γ.Component 1)]
    {G : Type (u+1)} [Group G] (ι : H →* G) (nd : IsMugerNondegenerate (γ.Component 1))
    (s : letI := BraidedFusionCategory.ofExisting k (γ.Component 1)
         ∃ (ρ : G →* BraidedAutEquivClass k (γ.Component 1)) (x : LiftClasses ρ),
           LiftClasses.HasSectors nd ι x (γ.picardMultiplication hf)) :
    γ.HasCrossedModel := by
  let := BraidedFusionCategory.ofExisting k (γ.Component 1)
  obtain ⟨_,_,h⟩ := s
  exact γ.hasCrossedModel_of_charge hf h.neutralCharge.some

end FusionGrading
end CatLib
