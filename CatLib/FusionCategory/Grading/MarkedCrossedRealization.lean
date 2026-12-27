/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:38:27 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardCrossedRealization
public import CatLib.FusionCategory.Grading.AssociatedLift

/-! # Associated lifts of crossed Picard realizations

The target of a realization with a braided marking has an associated
action. For a prescribed action, a compatible crossing on its homogeneous
pieces is the exact additional test for identifying the two lifts.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory CrossedBraiding
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
  {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]

namespace TensorReassociation.GradedStructure.FusionRealization
variable {H : Type (u+1)} [Category.{u} H] [Preadditive H] [Linear k H]
    {A : TensorReassociation H} {D : A.GradedStructure k G} {s : G → G → G → kˣ}
    (R : D.FusionRealization s)

/-- Bundle the original target and grading with the crossed structure. -/
def target [CategoricalGroupAction G R.C] [TensorGroupAction k G R.C]
    (B : CrossedBraiding R.grading) : Gauging.Crossed.{u,u+1} k G where
  carrier := R.C
  grading := R.grading
  crossing := B

/-- The marked extension uses the same category and grading as the realization. -/
def HasTarget (X : Gauging.Crossed.{u,u+1} k G) : Prop :=
  ∃ (_ : CategoricalGroupAction G R.C) (_ : TensorGroupAction k G R.C)
    (B : CrossedBraiding R.grading), R.target B = X

variable [Finite G]

theorem hasBraidedMarking_iff :
    R.HasBraidedMarking C ↔ ∃ (L : Discrete G ⥤ BraidedAut k C) (_ : L.Monoidal)
      (E : LiftedExtension L), R.HasTarget E.extension.total := by
  constructor
  · rintro ⟨a,t,B,p⟩
    let E : BraidedCrossedExtension k G C := ⟨R.target B,R.faithful,p.some⟩
    exact ⟨E.associatedLift.braidedFunctor,inferInstance,⟨E,E.comparison⟩,a,t,B,rfl⟩
  · rintro ⟨_,_,⟨⟨_,_,p⟩,_⟩,a,t,B,rfl⟩
    exact ⟨a,t,B,⟨p⟩⟩

omit [Finite G] in
/-- A criterion for a *specified* action, tested without choosing
comparison isomorphisms of translations. -/
theorem hasLift_iff_crossing (L : Discrete G ⥤ BraidedAut k C) [L.Monoidal] :
    (∃ E : LiftedExtension L, R.HasTarget E.extension.total) ↔
      ∃ E : BraidedCrossedExtension k G C, R.HasTarget E.total ∧
        Nonempty (E.total.crossing.LiftCrossing E.inclusion L) := by
  constructor
  · rintro ⟨E,t⟩
    exact ⟨E.extension,t,⟨E.lift.toCrossing E.extension.total.crossing⟩⟩
  · rintro ⟨E,t,⟨w⟩⟩
    exact ⟨⟨E,w.toComparison E.faithful⟩,t⟩

end TensorReassociation.GradedStructure.FusionRealization

namespace BraidedAutEquivClass.LiftClasses
variable [Finite G] [CharZero k] {L : Type (u+1)} [Group L]
    {ρ : L →* BraidedAutEquivClass k C} {nd : IsMugerNondegenerate C} {ι : G →* L}
    {x : LiftClasses ρ} {P : PicardMultiplication k G C}

/-- The fourth obstruction detects a marked crossed realization together
with its own associated action. The prescribed sector products stay fixed. -/
theorem HasSectors.sectorObstruction₄_eq_zero_iff_associated (p : HasSectors nd ι x P)
    {a : P.Reassociation} (h : P.CompatibleReassociation a) :
    sectorObstruction₄ nd ι x = 0 ↔
      ∃ s, ∃ R : (P.homogeneousGrading a).FusionRealization s,
        ∃ (T : Discrete G ⥤ BraidedAut k C) (_ : T.Monoidal) (E : LiftedExtension T),
          R.HasTarget E.extension.total := by
  rw [p.sectorObstruction₄_eq_zero_iff_marked h]
  exact exists_congr (fun _ => exists_congr (fun R => R.hasBraidedMarking_iff))

end BraidedAutEquivClass.LiftClasses
end CatLib
