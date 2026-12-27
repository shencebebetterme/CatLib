/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:58:12 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralRealization
public import CatLib.FusionCategory.Grading.CrossedReconstruction

/-! # Detecting central equivalences of braided crossed extensions

Apply the classification over a central marking to the neutral
half-braidings furnished by the crossed structure. The homogeneous
presentations need only be identified with the tagged systems of the
two gradings.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedCrossedExtension
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    {B : Type*} [Category* B] [BraidedFusionCategory k B]
    (X Y : BraidedCrossedExtension k G B)
    {H L : Type (u+1)} [Category.{u} H] [Category.{u} L]
    [Preadditive H] [Preadditive L] [Linear k H] [Linear k L]
    [MonoidalCategory H] [MonoidalCategory L] [MonoidalPreadditive H] [MonoidalPreadditive L]
    [MonoidalLinear k H] [MonoidalLinear k L]

theorem centralComparison_iff (S : HomogeneousSystem k G H) (T : HomogeneousSystem k G L)
    (J : B ⥤ H) [J.Monoidal] (K : B ⥤ L) [K.Monoidal]
    (b : ∀ W, HalfBraiding (J.obj W)) (c : ∀ W, HalfBraiding (K.obj W))
    (p : S.Comparison (X.total.grading.system X.faithful))
    (q : T.Comparison (Y.total.grading.system Y.faithful))
    (i : J ⋙ p.equiv.functor ⋙ X.total.grading.homogeneousInclusion ≅ X.inclusion)
    [i.hom.IsMonoidal]
    (j : K ⋙ q.equiv.functor ⋙ Y.total.grading.homogeneousInclusion ≅ Y.inclusion)
    [j.hom.IsMonoidal]
    (hi : PreservesHalfBraiding (p.equiv.functor ⋙ X.total.grading.homogeneousInclusion)
      i b X.markedHalf)
    (hj : PreservesHalfBraiding (q.equiv.functor ⋙ Y.total.grading.homogeneousInclusion)
      j c Y.markedHalf) :
    (∃ e : X.total.grading.GradedEquivalence Y.total.grading,
      ∃ z : X.inclusion ⋙ e.equiv.functor ≅ Y.inclusion,
        z.hom.IsMonoidal ∧ PreservesHalfBraiding e.equiv.functor z X.markedHalf Y.markedHalf) ↔
    (∃ t : S.Comparison T, ∃ z : J ⋙ t.equiv.functor ≅ K,
      z.hom.IsMonoidal ∧ PreservesHalfBraiding t.equiv.functor z b c) :=
  HomogeneousSystem.Realization.centralComparison_iff
    (p.pull (X.total.grading.realization X.faithful))
    (q.pull (Y.total.grading.realization Y.faithful))
    (i:=i) (j:=j) hi hj

end CatLib.BraidedCrossedExtension
