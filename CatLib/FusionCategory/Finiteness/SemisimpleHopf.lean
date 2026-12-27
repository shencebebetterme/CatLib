/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:09:34 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.HopfRepresentationCategories
public import CatLib.FusionCategory.Finiteness.FiberFunctors

/-! # Semisimple Hopf algebras of prescribed dimension (EGNO 9.1.7) -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteHopfAlgebra
open CategoryTheory Module
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteModuleRep.semisimpleFusion
universe w
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
  {J : Type w} (H : J → FiniteHopfAlgebra k) [∀ j, IsSemisimpleRing (H j).A]
  {d : ℕ} (hd : ∀ j, finrank k (H j).A = d)
local notation "Rep" i => FiniteModuleRep k (FiniteHopfAlgebra.A (H i))

omit [IsAlgClosed k] [CharZero k] in
/-- Forgetting the chosen algebra presentation and retaining the representations
with their fiber functor reflects isomorphism of the Hopf algebras. -/
theorem isomorphic_of_rep_equivalent {A B : FiniteHopfAlgebra k}
    (h : FiberEquivalent k (FiniteModuleRep.forget k A.A) (FiniteModuleRep.forget k B.A)) : A ≈ B := by
  apply Quotient.exact
  apply (TensorFiberPair.classification k).symm.injective
  exact Quotient.sound (show A.representations ≈ B.representations from h)

/-- Once the linear tensor classes are finite, the possible fiber functors
give just finitely many Hopf isomorphism classes. -/
theorem finite_semisimple_family_of_rep_categories
    (h : ∃ s : Finset J, ∀ j, ∃ i ∈ s, ∃ E : (Rep i) ≌ (Rep j),
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal) :
    ∃ t : Finset J, ∀ i, ∃ j ∈ t, H i ≈ H j := by
  classical
  obtain ⟨s,cover⟩ := h
  choose index mem equiv lin mon using cover
  let p (j : J) : s := ⟨index j, mem j⟩
  apply finite_representatives_of_finite_range p (Set.toFinite _)
  intro a ha
  let K := {i : J // p i = a}
  have transport (i : K) : ∃ E : (Rep a.val) ≌ (Rep i.val), E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
    have h : index i.val = a.val := congrArg Subtype.val i.property
    rw [← h]
    exact ⟨equiv i.val,lin i.val,mon i.val⟩
  choose e l m using transport
  let (i : K) := l i
  let (i : K) := (m i).some
  let F (i : K) := (e i).functor ⋙ FiniteModuleRep.forget k (H i.val).A
  let (i : K) : (F i).Additive := Functor.additive_of_preserves_binary_products _
  let (i : K) : (F i).Linear k := inferInstanceAs (((e i).functor ⋙ FiniteModuleRep.forget k (H i.val).A).Linear k)
  let (i : K) : (F i).Monoidal := inferInstanceAs (((e i).functor ⋙ FiniteModuleRep.forget k (H i.val).A).Monoidal)
  obtain ⟨t,ht⟩ := finite_vectorSpaceTensorFunctors k F (fun i X => (FiniteModuleRep.forget_obj_finite ((e i).functor.obj X)))
  refine ⟨t,fun i => ?_⟩
  obtain ⟨j,hj,f,hf⟩ := ht i
  have link (s : K) : FiberEquivalent k (F s) (FiniteModuleRep.forget k (H s.val).A) :=
    ⟨e s,l s,(m s).some,⟨Iso.refl _,inferInstanceAs (NatTrans.IsMonoidal (𝟙 ((e s).functor ⋙ FiniteModuleRep.forget k (H s.val).A)))⟩⟩
  have mid : FiberEquivalent k (F i) (F j) := by
    refine ⟨CategoryTheory.Equivalence.refl, inferInstanceAs ((𝟭 (Rep a.val)).Linear k),
      inferInstanceAs (𝟭 (Rep a.val)).Monoidal,?_⟩
    exact (show MonoidallyIsomorphic (F i) (F j) from ⟨f,hf⟩).trans
      (show MonoidallyIsomorphic (𝟭 _ ⋙ F j) (F j) from ⟨(F j).leftUnitor,inferInstance⟩).symm
  exact ⟨j,hj,isomorphic_of_rep_equivalent k ((link i).symm.trans (mid.trans (link j)))⟩

include hd in
/-- A finite subfamily represents all Hopf isomorphism types in a
fixed-dimensional family of semisimple Hopf algebras. -/
theorem finite_semisimple_family :
    ∃ t : Finset J, ∀ i, ∃ j ∈ t, H i ≈ H j :=
  finite_semisimple_family_of_rep_categories k H (finite_rep_categories k H hd)

/-- The isomorphism classes of semisimple Hopf algebras of dimension d. -/
abbrev SemisimpleClasses (d : ℕ) :=
  Quotient (Setoid.comap (fun H : {H : FiniteHopfAlgebra k // IsSemisimpleRing H.A ∧ finrank k H.A = d}
    => H.val) inferInstance)

/-- **Stefan's finiteness theorem** (EGNO Corollary 9.1.7). -/
theorem finite_semisimple_classes (d : ℕ) : Finite (SemisimpleClasses k d) := by
  let J := {H : FiniteHopfAlgebra k // IsSemisimpleRing H.A ∧ finrank k H.A = d}
  let (i : J) : IsSemisimpleRing i.val.A := i.property.1
  obtain ⟨t,cover⟩ := finite_semisimple_family k (fun i : J => i.val) (fun i => i.property.2)
  apply Finite.of_surjective (fun i : t => (Quotient.mk _ i.val : SemisimpleClasses k d))
  intro q
  obtain ⟨i,rfl⟩ := Quotient.exists_rep q
  obtain ⟨j,hj,h⟩ := cover i
  exact ⟨⟨j,hj⟩,Quotient.sound (Setoid.symm h)⟩

end CatLib.FiniteHopfAlgebra
