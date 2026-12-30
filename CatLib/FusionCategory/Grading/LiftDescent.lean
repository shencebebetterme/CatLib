/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:32:22 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PassageTransport
public import CatLib.FusionCategory.Grading.LiftReconstruction
public import CatLib.FusionCategory.Grading.CentralRealization

/-!
# Detecting a lifted equivalence on the graded pieces

A comparison of two central markings which also respects the passages
through their homogeneous pieces descends to the total categories. The
same marking isomorphism must work for both kinds of crossings.
-/

@[expose] public section
noncomputable section
namespace CatLib.HomogeneousSystem
open TensorFunctor (factorComposite)
open CategoryTheory MonoidalCategory Limits PreservesHalfBraiding
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G]
    {H K : Type (u+1)} [Category.{u} H] [Category.{u} K]
    [Preadditive H] [Preadditive K] [Linear k H] [Linear k K] [MonoidalCategory H]
    [MonoidalCategory K] [MonoidalPreadditive H] [MonoidalPreadditive K]
    [MonoidalLinear k H] [MonoidalLinear k K]
    {B : Type*} [Category* B] [BraidedFusionCategory k B]
    (S : HomogeneousSystem k G H) (J : B ⥤ H) (L : Discrete G ⥤ BraidedAut k B)
local notation "A" g:max => Functor.obj (BraidedAut.action L) (Discrete.mk g)

/-- The passage of each marked object out of a homogeneous sector. -/
abbrev Passages [L.Monoidal] :=
  ∀ {g : G} {m : H}, S.degree m = g → ∀ X : B, m ⊗ J.obj X ≅ J.obj ((A g).obj X) ⊗ m

variable {S J L} [J.Monoidal] [L.Monoidal] [IsAlgClosed k]
    {T : HomogeneousSystem k G K} {R : B ⥤ K} [R.Monoidal]
    {X Y : LiftedExtension L} (r : S.Realization X.extension.total.grading)
    (s : T.Realization Y.extension.total.grading)

/-- The passages on a chosen presentation induce the crossings of a lift. -/
def Realization.PreservesLift (i : J ⋙ r.functor ≅ X.extension.inclusion) (w : S.Passages J L) :=
  ∀ {g : G} {m : H} (h : S.degree m = g) (Z : B),
    PreservesPassage r.functor i (w h Z) (X.crossing.iso (h ▸ r.preserves m) Z)

def Comparison.PreservesLift (p : S.Comparison T) (i : J ⋙ p.equiv.functor ≅ R)
    (w : S.Passages J L) (v : T.Passages R L) :=
  ∀ {g : G} {m : H} (h : S.degree m = g) (Z : B),
    PreservesPassage p.equiv.functor i (w h Z) (v ((p.degree m).trans h) Z)

namespace Realization
variable [Finite G] {i : J ⋙ r.functor ≅ X.extension.inclusion} [i.hom.IsMonoidal]
    {j : R ⋙ s.functor ≅ Y.extension.inclusion} [j.hom.IsMonoidal]
    {w : S.Passages J L} {v : T.Passages R L}

omit [J.Monoidal] [i.hom.IsMonoidal] in
theorem matches_of_comp (h : r.PreservesLift (X := X) i w)
    (e : X.extension.total.grading.GradedEquivalence Y.extension.total.grading)
    (a : X.extension.inclusion ⋙ e.equiv.functor ≅ Y.extension.inclusion)
    (q : ∀ {g : G} {m : H} (p : S.degree m = g) (Z : B),
      PreservesPassage (r.functor ⋙ e.equiv.functor) (factorComposite i a) (w p Z)
        (Y.crossing.iso (e.preserves _ _ (p ▸ r.preserves m)) Z)) :
    X.crossing.Matches Y.crossing e a := by
  intro g m hm Z
  obtain ⟨n,p,⟨d⟩⟩ := r.exists_preimage ⟨g,m,hm⟩
  change S.degree n = g at p
  let t : r.functor.obj n ≅ m := X.extension.total.grading.homogeneousInclusion.mapIso d
  have z := (q p Z).of_comp_left (h p Z)
  have u := ChargeSquare.map_square e.equiv.functor
    (X.crossing.natural (p ▸ r.preserves n) hm t.hom Z)
  have y := Y.crossing.natural (e.preserves g _ (p ▸ r.preserves n)) (e.preserves _ _ hm)
    (e.equiv.functor.map t.hom) Z
  exact (u.charge y (a.hom.app Z) (a.hom.app ((A g).obj Z)) z.symm).symm

theorem liftedComparison_iff {b : ∀ W, HalfBraiding (J.obj W)}
    {c : ∀ W, HalfBraiding (R.obj W)}
    (hi : PreservesHalfBraiding r.functor i b X.extension.markedHalf)
    (hj : PreservesHalfBraiding s.functor j c Y.extension.markedHalf)
    (h : r.PreservesLift (X := X) i w) (q : s.PreservesLift (X := Y) j v) :
    X.IsEquivalent Y ↔ ∃ p : S.Comparison T, ∃ f : J ⋙ p.equiv.functor ≅ R,
      f.hom.IsMonoidal ∧ PreservesHalfBraiding p.equiv.functor f b c ∧ p.PreservesLift f w v := by
  let := s.ff.faithful
  let := s.ff.full
  rw [X.isEquivalent_iff_graded Y]
  constructor
  · rintro ⟨e,a,ha,d,t⟩
    obtain ⟨p,u,hu⟩ := r.restrictComparison s e
    let l := Functor.isoWhiskerLeft J u ≪≫ factorComposite i a
    let : l.hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal
      (Functor.whiskerLeft J u.hom ≫ (factorComposite i a).hom))
    obtain ⟨f,hf,eq⟩ := exists_paste_right (j := j) l
    have d' : PreservesHalfBraiding (p.equiv.functor ⋙ s.functor) l b Y.extension.markedHalf :=
      (hi.trans d).congr u
    rw [← eq] at d'
    refine ⟨p,f,hf,d'.of_comp_right hj,?_⟩
    intro g m hm Z
    have z : PreservesPassage (r.functor ⋙ e.equiv.functor) (factorComposite i a) (w hm Z)
        (Y.crossing.iso (e.preserves g _ (hm ▸ r.preserves m)) Z) :=
      (h hm Z).trans (t _ Z)
    have y : PreservesPassage (p.equiv.functor ⋙ s.functor) l (w hm Z)
        (Y.crossing.iso (((p.degree m).trans hm) ▸ s.preserves (p.equiv.functor.obj m)) Z) :=
      z.congr u (Y.crossing.natural _ _ (u.hom.app m) Z)
    rw [← eq] at y
    exact y.of_comp_right (q ((p.degree m).trans hm) Z)
  · rintro ⟨p,f,hf,d,t⟩
    obtain ⟨e,u,hu⟩ := r.gradedComparison (p.pull s)
    let l := Functor.isoWhiskerLeft J u ≪≫ factorComposite f j
    let : l.hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal
      (Functor.whiskerLeft J u.hom ≫ (factorComposite f j).hom))
    obtain ⟨a,ha,eq⟩ := exists_paste_left (i := i) l
    have d' : PreservesHalfBraiding (r.functor ⋙ e.equiv.functor) l b Y.extension.markedHalf :=
      (d.trans hj).congr u
    rw [← eq] at d'
    refine ⟨e,a,ha,of_comp_left r.toTensorGenerators d' hi,r.matches_of_comp h e a ?_⟩
    intro g m hm Z
    rw [eq]
    exact ((t hm Z).trans (q ((p.degree m).trans hm) Z)).congr u
      (Y.crossing.natural _ _ (u.hom.app m) Z)

end Realization
end CatLib.HomogeneousSystem
