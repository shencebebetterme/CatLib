/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:33:51 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TaggedRealization
public import CatLib.CategoryTheory.Monoidal.ReflectTransformation

/-! # Equivalence of extensions detected before additive completion

Two homogeneous systems produce graded-equivalent fusion categories iff
the original systems are related by a degree-preserving linear tensor
equivalence. The condition on the right only involves the pieces and
their multiplication, with no functor on mixed sums. Compare ENO, *Fusion
categories and homotopy theory*, §§6 and 8.
-/

@[expose] public section
noncomputable section
namespace CatLib.HomogeneousSystem
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [Group G]
  {H K : Type (u+1)} [Category.{u} H] [Category.{u} K] [Preadditive H] [Preadditive K]
  [Linear k H] [Linear k K] [MonoidalCategory H] [MonoidalCategory K]
  [MonoidalPreadditive H] [MonoidalPreadditive K] [MonoidalLinear k H] [MonoidalLinear k K]
  (S : HomogeneousSystem k G H) (T : HomogeneousSystem k G K)

/-- A linear equivalence of homogeneous systems, with tensorators comparing
their multiplication and exact preservation of the degree labels. -/
structure Comparison where
  equiv : H ≌ K
  [additive : equiv.functor.Additive]
  [linear : equiv.functor.Linear k]
  [monoidal : equiv.functor.Monoidal]
  degree (X : H) : T.degree (equiv.functor.obj X) = S.degree X

attribute [instance] Comparison.additive Comparison.linear Comparison.monoidal

variable [IsAlgClosed k] [Finite G] {S T}

section
variable {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [Fintype (SimpleClass C)]
    {γ : FusionGrading k C G}

/-- Index a given realization by the source of a comparison. -/
def Comparison.pull (e : S.Comparison T) (r : T.Realization γ) : S.Realization γ where
  functor := e.equiv.functor ⋙ r.functor
  ff := e.equiv.fullyFaithfulFunctor.comp r.ff
  generate X := by
    obtain ⟨n,V,⟨i⟩⟩ := r.generate X
    exact ⟨n,e.equiv.inverse.obj ∘ V,⟨biproduct.mapIso
      (fun t => r.functor.mapIso (e.equiv.counitIso.app (V t))) ≪≫ i⟩⟩
  preserves X := by
    rw [← e.degree X]
    exact r.preserves _

end

/-- A comparison on the pieces identifies the first multiplication with its
image inside the second extension. -/
def Comparison.realization (e : S.Comparison T) : S.Realization T.grading :=
  e.pull T.canonical

/-- Realize the comparison by a graded strong monoidal equivalence on mixed sums. -/
def Comparison.extend (e : S.Comparison T) : S.grading.GradedEquivalence T.grading :=
  e.realization.extend

section
variable {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [Fintype (SimpleClass C)]
    {γ : FusionGrading k C G}

/-- Conversely, use the chosen tagged inverses to compare two systems inside
one graded category. The degree statement also holds for the zero objects. -/
def Realization.compareWith (r : S.Realization γ) (s : T.Realization γ) : S.Comparison T := by
  let a := r.tagEquivalence
  let b := s.tagEquivalence
  letI := b.inverseMonoidal
  exact {
    equiv := a.trans b.symm
    additive := inferInstanceAs (a.functor ⋙ b.inverse).Additive
    linear := inferInstanceAs ((a.functor ⋙ b.inverse).Linear k)
    monoidal := inferInstanceAs (a.functor ⋙ b.inverse).Monoidal
    degree := fun X => s.tagEquivalence_inverse_degree (r.tags.obj X) }

/-- The comparison with the second system realizes the initial functor on
each homogeneous piece. -/
def Realization.compareWithIso (r : S.Realization γ) (s : T.Realization γ) :
    (r.compareWith s).equiv.functor ⋙ s.functor ≅ r.functor :=
  let a := r.tagEquivalence
  let b := s.tagEquivalence
  let U := γ.homogeneousInclusion
  (Functor.isoWhiskerLeft (a.functor ⋙ b.inverse) s.forgetTags.symm) ≪≫
    (Functor.associator a.functor b.inverse (b.functor ⋙ U)) ≪≫
    Functor.isoWhiskerLeft a.functor (b.invFunIdAssoc U) ≪≫ r.forgetTags

instance (r : S.Realization γ) (s : T.Realization γ) : (r.compareWithIso s).hom.IsMonoidal := by
  let a := r.tagEquivalence
  let b := s.tagEquivalence
  let U := γ.homogeneousInclusion
  let := b.inverseMonoidal
  have h : (b.invFunIdAssoc U).hom.IsMonoidal :=
    inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator b.inverse b.functor U).inv ≫
      Functor.whiskerRight b.counitIso.hom U ≫ U.leftUnitor.hom))
  exact (inferInstance : (Functor.whiskerLeft (a.functor ⋙ b.inverse) s.forgetTags.inv ≫
    (Functor.associator a.functor b.inverse (b.functor ⋙ U)).hom ≫
    Functor.whiskerLeft a.functor (b.invFunIdAssoc U).hom ≫ r.forgetTags.hom).IsMonoidal)

end

/-- Compare a realization in the completion with the singleton inclusion. -/
def Realization.compare (r : S.Realization T.grading) : S.Comparison T :=
  r.compareWith T.canonical

/-- The comparison agrees with the prescribed realization. -/
def Realization.compareIso (r : S.Realization T.grading) :
    r.compare.equiv.functor ⋙ T.inclusion ≅ r.functor :=
  r.compareWithIso T.canonical

instance (r : S.Realization T.grading) : r.compareIso.hom.IsMonoidal :=
  inferInstanceAs (r.compareWithIso T.canonical).hom.IsMonoidal

variable (S T)

/-- Equivalence of the graded fusion extensions is detected entirely on the
homogeneous pieces and their coherent multiplication. -/
theorem gradedEquivalence_iff :
    Nonempty (S.grading.GradedEquivalence T.grading) ↔ Nonempty (S.Comparison T) :=
  (S.classification T.grading).trans
    ⟨Nonempty.map Realization.compare,Nonempty.map Comparison.realization⟩

/-- Classification with a fixed marking, in particular for the embeddings
of a common neutral category `B`. The comparison on the right only sees `H`
and `K`. Every identification in the statement is monoidal. -/
theorem gradedEquivalence_over_iff {B : Type*} [Category* B] [MonoidalCategory B]
    (N : B ⥤ H) [N.Monoidal] (J : B ⥤ K) [J.Monoidal] :
    (∃ e : S.grading.GradedEquivalence T.grading,
      ∃ i : N ⋙ S.inclusion ⋙ e.equiv.functor ≅ J ⋙ T.inclusion, i.hom.IsMonoidal) ↔
    (∃ p : S.Comparison T, ∃ i : N ⋙ p.equiv.functor ≅ J, i.hom.IsMonoidal) := by
  rw [S.classification_over T.grading N (J ⋙ T.inclusion)]
  constructor
  · rintro ⟨r,i,hi⟩
    let f := Functor.associator N r.compare.equiv.functor T.inclusion ≪≫
      Functor.isoWhiskerLeft N r.compareIso ≪≫ i
    have : f.hom.IsMonoidal :=
      inferInstanceAs (NatTrans.IsMonoidal
        ((Functor.associator N r.compare.equiv.functor T.inclusion).hom ≫
          Functor.whiskerLeft N r.compareIso.hom ≫ i.hom))
    exact ⟨r.compare,monoidalIso_of_whiskerRight _ _ T.inclusion f⟩
  · rintro ⟨p,i,hi⟩
    exact ⟨p.realization,(Functor.associator N p.equiv.functor T.inclusion).symm ≪≫
      Functor.isoWhiskerRight i T.inclusion, (inferInstance : NatTrans.IsMonoidal
        ((Functor.associator N p.equiv.functor T.inclusion).inv ≫
          Functor.whiskerRight i.hom T.inclusion))⟩

end CatLib.HomogeneousSystem
