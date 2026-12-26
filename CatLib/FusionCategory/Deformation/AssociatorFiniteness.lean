/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:58:24 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.AssociatorBasedRing
public import CatLib.FusionCategory.Deformation.RecouplingRigidity
public import CatLib.TensorCategory.Classification
public import CatLib.TensorCategory.CategorificationClasses

/-! # Finiteness of families of infinitesimally rigid categorifications

Use only the image of the given family in the associator scheme. The
representatives can then be chosen from the original family, and their
linear monoidal equivalences carry each labelled simple to its namesake.

See Etingof, Nikshych and Ostrik, *On fusion categories*, Theorem 2.30.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionMultiplicity
universe u v

variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Field k]

namespace FusionMultiplicity.Rules
variable {N : Rules I M}

/-- The identity functor underlying a change of bases fixes all the simple lines. -/
theorem Recoupling.equivalent_lines_of_mem_orbit (A : N.Recoupling k) {D : N.Recoupling k}
    (h : D ∈ MulAction.orbit (N.VertexGauge k) A) :
    ∃ E : A.Space ≌ D.Space, E.functor.Linear k ∧ Nonempty E.functor.Monoidal ∧
      ∀ i : I, Nonempty (E.functor.obj (GradedVec.line k i) ≅ GradedVec.line k i) := by
  obtain ⟨g,rfl⟩ := h
  exact ⟨VertexGauge.equivalence g A,inferInstance,⟨inferInstance⟩,fun _ => ⟨Iso.refl _⟩⟩

/-- Any family of infinitesimally rigid recouplings has finitely many gauge
orbits, with representatives indexed by members of the family itself. -/
theorem finite_rigid_family [IsAlgClosed k] {J : Type*} (x : J → N.Recoupling k)
    (h : ∀ j, (x j).InfinitesimallyRigid) :
    ∃ T : Finset J, ∀ i, ∃ j ∈ T, x i ∈ MulAction.orbit (N.VertexGauge k) (x j) := by
  classical
  have := N.gaugeAlgebra_isDomain k
  obtain ⟨S,hs,cover⟩ := (recouplingChart N k).finite_representatives (Set.range x)
    (by rintro _ ⟨i,rfl⟩; exact (x i).rigidAt (h i))
  let lift : S → J := fun a => (hs a a.property).choose
  have hl (a : S) : x (lift a) = a.val := (hs a a.property).choose_spec
  refine ⟨S.attach.image lift,fun i => ?_⟩
  obtain ⟨y,hy,hiy⟩ := cover (x i) (Set.mem_range_self i)
  let a : S := ⟨y,hy⟩
  exact ⟨lift a,Finset.mem_image_of_mem _ (Finset.mem_attach S a),by rw [hl]; exact hiy⟩

end FusionMultiplicity.Rules

namespace Categorification
variable {R : Type*} [Ring R] {B : BasedRingData I R} [IsAlgClosed k]
    {C D : Type*} [Category.{0} C] [Category.{0} D]
    [FusionCategory k C] [FusionCategory k D] (P : Categorification B k C)
    (Q : Categorification B k D)

/-- A single gauge orbit gives a single based tensor equivalence class.
This uses the original categorifications, including their chosen labels. -/
theorem basedEquivalent_of_mem_orbit
    (h : Q.associator ∈ MulAction.orbit (P.rules.VertexGauge k) P.associator) :
    P.BasedEquivalent Q := by
  obtain ⟨J,lin,⟨mon⟩,lines⟩ := P.associator.equivalent_lines_of_mem_orbit h
  let := P.associatorEquivalence.inverseMonoidal
  let E := (P.associatorEquivalence.symm.trans J).trans Q.associatorEquivalence
  refine ⟨E,?_,⟨?_⟩,?_⟩
  · exact inferInstanceAs ((P.associatorEquivalence.inverse ⋙ J.functor ⋙
      Q.associatorEquivalence.functor).Linear k)
  · exact (inferInstance : ((P.associatorEquivalence.inverse ⋙ J.functor) ⋙
      Q.associatorEquivalence.functor).Monoidal)
  · intro i
    let p := P.associatorEquivalence.inverse.mapIso (P.associatorEquivalenceLineIso i).symm ≪≫
      (P.associatorEquivalence.unitIso.app _).symm
    exact ⟨Q.associatorEquivalence.functor.mapIso (J.functor.mapIso p ≪≫ (lines i).some) ≪≫
      Q.associatorEquivalenceLineIso i⟩

/-- A family of categorifications of a fixed based ring whose extracted
associators are infinitesimally rigid has finitely many based tensor types. -/
theorem finite_family_of_infinitesimallyRigid {J : Type*}
    {X : J → Type u} [∀ i, Category.{0} (X i)] [∀ i, FusionCategory k (X i)]
    (F : ∀ i, Categorification B k (X i)) (h : ∀ i, (F i).associator.InfinitesimallyRigid) :
    ∃ T : Finset J, ∀ i, ∃ j ∈ T, (F j).BasedEquivalent (F i) := by
  cases isEmpty_or_nonempty J with
  | inl hempty => exact ⟨∅,fun i => isEmptyElim i⟩
  | inr hne =>
    let N := (F hne.some).rules
    let x : J → N.Recoupling k := fun i => (F i).associator
    obtain ⟨T,cover⟩ := Rules.finite_rigid_family x h
    refine ⟨T,fun i => ?_⟩
    obtain ⟨j,hj,ho⟩ := cover i
    exact ⟨j,hj,(F j).basedEquivalent_of_mem_orbit (F i) ho⟩

set_option linter.checkUnivs false in
/-- All categorifications of `B` with objects and morphisms in assigned
universes. The second component records the basis labelling. -/
abbrev Model {I : Type*} (B : BasedRingData I R) (k : Type*) [Field k] :=
  Σ X : FusionModel.{u,v,_} k, Categorification B k X.carrier

/-- The finite family theorem applied to all categorifications. Its
representatives are actual fusion categories carrying identifications
of their Grothendieck rings with the prescribed based ring. -/
theorem finite_of_infinitesimallyRigid (B : BasedRingData I R) (k : Type) [Field k] [IsAlgClosed k]
    (h : ∀ {X : Type u} [Category.{0} X] [FusionCategory k X]
      (Q : Categorification B k X), Q.associator.InfinitesimallyRigid) :
    ∃ T : Finset (Model.{u,0} B k), ∀ {X : Type u} [Category.{0} X] [FusionCategory k X]
      (Q : Categorification B k X), ∃ P ∈ T, P.2.BasedEquivalent Q := by
  obtain ⟨T,cover⟩ := finite_family_of_infinitesimallyRigid
    (X := fun i : Model.{u,0} B k => i.1.carrier) (fun i => i.2) (fun i => h i.2)
  refine ⟨T,?_⟩
  intro X _ _ Q
  exact cover ⟨⟨X⟩,Q⟩


/-- Based tensor-equivalence classes retain the chosen identification
of the simple classes with the basis of `B`. -/
def modelSetoid {I : Type*} (B : BasedRingData I R) (k : Type*) [Field k] :
    Setoid (Model.{u,v} B k) where
  r P Q := P.2.BasedEquivalent Q.2
  iseqv := ⟨fun P => BasedEquivalent.refl P.2,fun h => BasedEquivalent.symm h,
    fun h g => BasedEquivalent.trans h g⟩

/-- Quotient form of the finite family theorem, with respect to linear
monoidal equivalences preserving every distinguished basis class. -/
theorem finite_quotient_of_infinitesimallyRigid (B : BasedRingData I R) (k : Type)
    [Field k] [IsAlgClosed k]
    (h : ∀ {X : Type u} [Category.{0} X] [FusionCategory k X]
      (Q : Categorification B k X), Q.associator.InfinitesimallyRigid) :
    Finite (Quotient (modelSetoid.{u,0} B k)) := by
  obtain ⟨T,cover⟩ := finite_of_infinitesimallyRigid B k h
  apply Finite.of_surjective (fun x : T => Quotient.mk (modelSetoid.{u,0} B k) x.val)
  intro q
  obtain ⟨Q,rfl⟩ := Quotient.exists_rep q
  obtain ⟨P,hP,e⟩ := cover Q.2
  exact ⟨⟨P,hP⟩,Quotient.sound e⟩

end Categorification
end CatLib
