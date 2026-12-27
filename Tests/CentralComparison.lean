/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:58:53 +08:00
-/
import CatLib.FusionCategory.Grading.CentralExtraction

/-! # Testing central comparisons on the two canonical completions -/

open CategoryTheory MonoidalCategory CatLib PreservesHalfBraiding
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
universe u

example {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    {H L : Type (u+1)} [Category.{u} H] [Category.{u} L]
    [Preadditive H] [Preadditive L] [Linear k H] [Linear k L]
    [MonoidalCategory H] [MonoidalCategory L] [MonoidalPreadditive H] [MonoidalPreadditive L]
    [MonoidalLinear k H] [MonoidalLinear k L]
    (S : HomogeneousSystem k G H) (T : HomogeneousSystem k G L)
    {B : Type*} [Category* B] [MonoidalCategory B]
    (J : B ⥤ H) [J.Monoidal] (K : B ⥤ L) [K.Monoidal]
    (b : ∀ W, HalfBraiding (J.obj W)) (c : ∀ W, HalfBraiding (K.obj W))
    (d : ∀ W, HalfBraiding ((J ⋙ S.inclusion).obj W))
    (f : ∀ W, HalfBraiding ((K ⋙ T.inclusion).obj W))
    (hi : PreservesHalfBraiding S.inclusion (Iso.refl (J ⋙ S.inclusion)) b d)
    (hj : PreservesHalfBraiding T.inclusion (Iso.refl (K ⋙ T.inclusion)) c f) :
    (∃ e : S.grading.GradedEquivalence T.grading,
      Over e.equiv.functor (J ⋙ S.inclusion) (K ⋙ T.inclusion) d f) ↔
    (∃ p : S.Comparison T, Over p.equiv.functor J K b c) := by
  let : (Iso.refl (J ⋙ S.canonical.functor)).hom.IsMonoidal :=
    inferInstanceAs (NatTrans.IsMonoidal (𝟙 (J ⋙ S.canonical.functor)))
  let : (Iso.refl (K ⋙ T.canonical.functor)).hom.IsMonoidal :=
    inferInstanceAs (NatTrans.IsMonoidal (𝟙 (K ⋙ T.canonical.functor)))
  exact S.canonical.centralComparison_iff T.canonical (J:=J) (L:=K)
    (i:=Iso.refl _) (j:=Iso.refl _) hi hj

#print axioms CatLib.HomogeneousSystem.Realization.centralComparison_iff
#print axioms CatLib.BraidedCrossedExtension.centralComparison_iff
#print axioms CatLib.BraidedCrossedExtension.exists_central_marking
