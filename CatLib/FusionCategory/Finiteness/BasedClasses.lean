/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 20:18:52 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.TensorClasses
public import CatLib.TensorCategory.CategorificationClasses
public import CatLib.CategoryTheory.Abelian.SimpleEquivalence
import CatLib.TensorCategory.SimpleClassDuality
import CatLib.TensorCategory.Braided.Fusion
import CatLib.TensorCategory.UnitScalar
import CatLib.CategoryTheory.Monoidal.GrothendieckFunctor
import CatLib.TensorCategory.Functor.Equivalence.Laws
import CatLib.FusionCategory.Deformation.Ocneanu.Theorems

/-! # Ocneanu finiteness with labels and arbitrary universes

We use the orbit bound of R218–219, first replacing the skeleton presentation
of the ring by the object presentation. For the marked version we refine each
unmarked orbit by the permutation induced on the given basis. In particular
the ambient category need not have a simple unit.
-/

@[expose] public section
namespace CatLib.Categorification

open CategoryTheory
universe u v w x y
variable {I : Type y} {R : Type x} [Ring R] {B : BasedRingData I R}
    {k : Type w} [Field k]

/-- A labelling by simples is also an unmarked identification of the
distinguished subsets of the two rings. -/
theorem image_simples {C : Type u} [Category.{v} C] [MultifusionCategory k C]
    (Q : Categorification B k C) :
    Q.ringEquiv.symm '' Set.range (fun i : SimpleClass C => GrothendieckRing.of i.rep) =
      Set.range B.basis := by
  ext a
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    obtain ⟨j, rfl⟩ := Q.indices.surjective i
    exact ⟨j, (Q.ringEquiv.eq_symm_apply).mpr (Q.on_basis j)⟩
  · rintro ⟨j, rfl⟩
    exact ⟨_, ⟨Q.indices j, rfl⟩, Q.ringEquiv.symm_apply_eq.mpr (Q.on_basis j).symm⟩

variable [IsAlgClosed k] [CharZero k]

/-- A bound for any prescribed integral basis. No positivity needs to be
assumed in advance, since each witness already realizes it by simples. -/
theorem exists_basis_bound (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (b : Module.Basis I ℤ R) :
    ∃ N : ℕ, ∀ (C : Fin (N + 1) → Type u) [∀ i, Category.{v} (C i)]
      [∀ i, MultifusionCategory k (C i)],
      (∀ i, ∃ e : GrothendieckRing (C i) ≃+* R,
        e '' Set.range (fun a : SimpleClass (C i) => GrothendieckRing.of a.rep) =
          Set.range b) →
      ∃ i j, i ≠ j ∧ (tensorFamilySetoid k C).r i j := by
  obtain ⟨N, hN⟩ := CatLib.TensorCategory.Ocneanu.exists_bound.{w,v,u} k b
  refine ⟨N, ?_⟩
  intro C _ _ h
  let : ∀ i, CatLib.AdmitsMultifusion k (C i) := fun i => AdmitsMultifusion.ofExisting k (C i)
  have h' (i) : ∃ e : CatLib.GrothendieckRing (C i) ≃+* R,
      e '' CatLib.GrothendieckRing.simpleClasses (C i) = Set.range b := by
    rw [GrothendieckRing.simpleClasses_eq_range]
    exact h i
  obtain ⟨i, j, ne, e⟩ := hN C h'
  obtain ⟨E, mon, _, lin⟩ := (TensorCategory.isTensorEquivalent_iff k _ _).mp e
  exact ⟨i, j, ne, E, lin, ⟨mon⟩⟩

section Family
variable {J : Type*} {C : J → Type u} [∀ i, Category.{v} (C i)]
    [∀ i, MultifusionCategory k (C i)]

theorem finite_multifusion_classes (Q : ∀ i, Categorification B k (C i)) :
    Finite (Quotient (tensorFamilySetoid k C)) := by
  obtain ⟨N, hN⟩ := exists_basis_bound.{u,v} k B.basis
  apply finite_quotient_of_bound
  exact ⟨N, fun X => hN (fun i => C (X i)) fun i =>
    ⟨(Q (X i)).ringEquiv.symm, (Q (X i)).image_simples⟩⟩

/-- Representatives of unmarked classes, chosen within the given family. -/
theorem finite_multifusion_family (Q : ∀ i, Categorification B k (C i)) :
    ∃ T : Finset J, ∀ j, ∃ i ∈ T, ∃ e : C i ≌ C j,
      e.functor.Linear k ∧ Nonempty e.functor.Monoidal :=
  (finite_quotient_iff_finite_representatives (tensorFamilySetoid k C)).mp
    (finite_multifusion_classes Q)

/-- Finite representatives with the prescribed labelling fixed. Each
unmarked orbit splits into at most as many parts as there are permutations
of the basis. An inhabited family already implies the basis is finite. -/
theorem finite_based_multifusion_family (Q : ∀ i, Categorification B k (C i)) :
    ∃ T : Finset J, ∀ i, ∃ j ∈ T, (Q j).BasedEquivalent (Q i) := by
  classical
  cases isEmpty_or_nonempty J with
  | inl _ => exact ⟨∅, fun i => isEmptyElim i⟩
  | inr h =>
    let := FiniteAbelianCategory.finite_simples (k := k) (C := C h.some)
    let : Finite I := Finite.of_equiv _ (Q h.some).indices.symm
    obtain ⟨T, cover⟩ := finite_multifusion_family Q
    let P (a : T × Equiv.Perm I) (j : J) :=
      ∃ e : C j ≌ C a.1.val, e.functor.Linear k ∧ Nonempty e.functor.Monoidal ∧
        ∀ l, Nonempty (e.functor.obj ((Q j).indices l).rep ≅ ((Q a.1.val).indices (a.2 l)).rep)
    refine finite_representatives_of_finite_cover P (fun j i => (Q j).BasedEquivalent (Q i)) ?_ ?_
    · intro i
      obtain ⟨t, ht, e, lin, ⟨mon⟩⟩ := cover i
      let := e.inverseMonoidal
      let p := (Q i).indices.trans (SimpleClass.equivOfEquivalence e.symm)
      let σ := p.trans (Q t).indices.symm
      refine ⟨(⟨t, ht⟩, σ), e.symm, inferInstanceAs (e.inverse.Linear k), ⟨inferInstance⟩, ?_⟩
      intro l
      have eq : (Q t).indices (σ l) = p l := (Q t).indices.apply_symm_apply _
      exact ⟨(SimpleClass.mapRepIso e.inverse ((Q i).indices l)).symm ≪≫
        eqToIso (congrArg SimpleClass.rep eq.symm)⟩
    · rintro a j i ⟨e, le, ⟨me⟩, he⟩ ⟨f, lf, ⟨mf⟩, hf⟩
      let := f.inverseMonoidal
      exact ⟨e.trans f.symm, inferInstanceAs ((e.functor ⋙ f.inverse).Linear k), ⟨inferInstance⟩,
        fun l => ⟨f.inverse.mapIso ((he l).some ≪≫ (hf l).some.symm) ≪≫
          (f.unitIso.app _).symm⟩⟩

end Family

/-- Finiteness of marked semisimple realizations in arbitrary universes.
Finite rank upgrades each semisimple multitensor category to multifusion. -/
theorem SemisimpleModel.finite_classes [Finite I] (B : BasedRingData I R) (k : Type w)
    [Field k] [IsAlgClosed k] [CharZero k] :
    Finite (Quotient (equivalenceRel B k : Setoid (SemisimpleModel.{u,v} B k))) := by
  let : ∀ M : SemisimpleModel.{u,v} B k, MultifusionCategory k M.C := fun M => by
    let : Finite (SimpleClass M.C) := Finite.of_equiv _ M.identification.indices
    let := IsMultifusionCategory.ofSemisimple k M.C
      (SemisimpleMultitensorCategory.semisimple (k := k))
    exact MultifusionCategory.ofExisting k M.C
  apply (finite_quotient_iff_finite_representatives _).mpr
  exact finite_based_multifusion_family (C := fun M : SemisimpleModel.{u,v} B k => M.C)
    (fun M => M.identification)

end CatLib.Categorification
