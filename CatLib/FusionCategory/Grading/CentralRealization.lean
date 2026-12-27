/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:57:33 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralSquareDescent
public import CatLib.FusionCategory.Grading.Classification

/-! # Central markings under graded completion

The same classification holds for any two realizations of the systems.
The chosen half-braidings must match under the realization functors.
No extension of an arbitrary half-braiding is assumed.
-/

@[expose] public section
noncomputable section
namespace CatLib.HomogeneousSystem.Realization
open CategoryTheory MonoidalCategory Limits PreservesHalfBraiding
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    {H K C D : Type (u+1)} [Category.{u} H] [Category.{u} K] [Category.{u} C] [Category.{u} D]
    [Preadditive H] [Preadditive K] [Linear k H] [Linear k K] [MonoidalCategory H]
    [MonoidalCategory K] [MonoidalPreadditive H] [MonoidalPreadditive K]
    [MonoidalLinear k H] [MonoidalLinear k K]
    [FusionCategory k C] [FusionCategory k D] [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    {S : HomogeneousSystem k G H} {T : HomogeneousSystem k G K}
    {γ : FusionGrading k C G} {δ : FusionGrading k D G}
    (r : S.Realization γ) (s : T.Realization δ)

/-- Matching two realizations of the same system preserves degrees,
even for a zero object tagged by an arbitrary group element. -/
theorem gradedComparison (t : S.Realization δ) :
    ∃ e : γ.GradedEquivalence δ, ∃ i : r.functor ⋙ e.equiv.functor ≅ t.functor,
      i.hom.IsMonoidal := by
  let u := r.toTensorGenerators.compare t.toTensorGenerators
  have preserves (g : G) (X : C) (hx : γ.component k C g X) :
      δ.component k D g (u.equiv.functor.obj X) := by
    obtain ⟨Y,hY,⟨a⟩⟩ := r.exists_preimage ⟨g,X,hx⟩
    change S.degree Y = g at hY
    let i : r.functor.obj Y ≅ X := γ.homogeneousInclusion.mapIso a
    subst g
    exact (δ.component k D _).prop_of_iso
      ((u.iso.app Y).symm ≪≫ u.equiv.functor.mapIso i) (t.preserves Y)
  exact ⟨{ equiv := u.equiv, preserves := preserves },u.iso,u.compatible⟩

/-- Restrict a graded equivalence to two chosen homogeneous presentations. -/
theorem restrictComparison (e : γ.GradedEquivalence δ) :
    ∃ p : S.Comparison T, ∃ a : p.equiv.functor ⋙ s.functor ≅ r.functor ⋙ e.equiv.functor,
      a.hom.IsMonoidal := by
  let t := S.restrict δ (r.extend.trans e)
  let a : t.functor ≅ r.functor ⋙ e.equiv.functor :=
    (Functor.associator S.inclusion r.extend.equiv.functor e.equiv.functor).symm ≪≫
      Functor.isoWhiskerRight r.restriction e.equiv.functor
  let : a.hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal
    ((Functor.associator S.inclusion r.extend.equiv.functor e.equiv.functor).inv ≫
      Functor.whiskerRight r.restriction.hom e.equiv.functor))
  exact ⟨t.compareWith s,t.compareWithIso s ≪≫ a,
    inferInstanceAs (NatTrans.IsMonoidal ((t.compareWithIso s).hom ≫ a.hom))⟩

/-- A central marking on the total categories can be tested before
adjoining finite sums of objects of different degrees. -/
theorem centralComparison_iff {B : Type*} [Category* B] [MonoidalCategory B]
    {J : B ⥤ H} [J.Monoidal] {L : B ⥤ K} [L.Monoidal]
    {U : B ⥤ C} [U.Monoidal] {V : B ⥤ D} [V.Monoidal]
    {b : ∀ W, HalfBraiding (J.obj W)} {c : ∀ W, HalfBraiding (L.obj W)}
    {d : ∀ W, HalfBraiding (U.obj W)} {f : ∀ W, HalfBraiding (V.obj W)}
    {i : J ⋙ r.functor ≅ U} [i.hom.IsMonoidal]
    {j : L ⋙ s.functor ≅ V} [j.hom.IsMonoidal]
    (hi : PreservesHalfBraiding r.functor i b d)
    (hj : PreservesHalfBraiding s.functor j c f) :
    (∃ e : γ.GradedEquivalence δ, Over e.equiv.functor U V d f) ↔
    (∃ p : S.Comparison T, Over p.equiv.functor J L b c) := by
  let := s.ff.full
  let := s.ff.faithful
  constructor
  · rintro ⟨e,h⟩
    obtain ⟨p,a,ha⟩ := r.restrictComparison s e
    refine ⟨p,(Over.comp_right_iff hj).mp ?_⟩
    exact ((Over.comp_left_iff r.toTensorGenerators hi).mpr h).congr a
  · rintro ⟨p,h⟩
    obtain ⟨e,a,ha⟩ := r.gradedComparison (p.pull s)
    refine ⟨e,(Over.comp_left_iff r.toTensorGenerators hi).mp ?_⟩
    exact ((Over.comp_right_iff hj).mpr h).congr a

end CatLib.HomogeneousSystem.Realization
