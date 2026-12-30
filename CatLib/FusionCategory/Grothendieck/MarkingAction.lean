/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:00:45 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.MarkedClasses
public import CatLib.FusionCategory.Grothendieck.MarkedTable
public import CatLib.FusionCategory.Grothendieck.RealizationRelabel
public import Mathlib.GroupTheory.GroupAction.Defs

/-! # Changing the marking of a fusion table realization

A table automorphism acts on a marking by precomposition with its inverse.
With this left action convention, a permutation carries one marked class to
another exactly when a linear monoidal equivalence sends each simple object
to the simple object with the permuted label. Forgetting the marking
identifies exactly the classes in a common orbit.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable.Realization
open CategoryTheory TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe u v w u' v'

variable {k : Type w} [Field k] [IsAlgClosed k]
  {n : ℕ} {t : FusionTable n} {unit dual} {h : t.Laws unit dual}

section
variable (P : Realization.{u,v,w} k h) (Q : Realization.{u',v',w} k h)

/-- Change only the numbering of simple objects. -/
def changeMarking (σ : t.automorphisms) : Realization.{u,v,w} k h :=
  P.relabelBy h (σ⁻¹).val (fun i j a => ((σ⁻¹).property i j a).symm)

@[simp] theorem changeMarking_labels (σ : t.automorphisms) (i : Fin n) :
    (P.changeMarking σ).labels i = P.labels (σ.val.symm i) := rfl

/-- An equivalence inducing a prescribed permutation of labels. The categories
may have different object and morphism universes. -/
def Carries (σ : t.automorphisms) : Prop :=
  ∃ E : P.C ≌ Q.C, E.functor.Linear k ∧ Nonempty E.functor.Monoidal ∧
    ∀ i, Nonempty (E.functor.obj (P.labels i).rep ≅ (Q.labels (σ.val i)).rep)

theorem changeMarking_congr (σ : t.automorphisms)
    (e : P.identification.BasedEquivalent Q.identification) :
    (P.changeMarking σ).identification.BasedEquivalent (Q.changeMarking σ).identification := by
  obtain ⟨E,lin,mon,w⟩ := e
  exact ⟨E,lin,mon,fun i => w (σ.val.symm i)⟩

theorem changeMarking_based_iff (σ : t.automorphisms) :
    (P.changeMarking σ).identification.BasedEquivalent Q.identification ↔
      P.Carries Q σ := by
  constructor
  · rintro ⟨E,lin,mon,w⟩
    refine ⟨E,lin,mon,fun i => ?_⟩
    have a : Nonempty (E.functor.obj (P.labels (σ.val.symm (σ.val i))).rep ≅
        (Q.labels (σ.val i)).rep) := w (σ.val i)
    rwa [Equiv.symm_apply_apply] at a
  · rintro ⟨E,lin,mon,w⟩
    refine ⟨E,lin,mon,fun i => ?_⟩
    have a := w (σ.val.symm i)
    rwa [Equiv.apply_symm_apply] at a

omit [IsAlgClosed k] in
theorem carries_one_iff :
    P.Carries Q 1 ↔ P.identification.BasedEquivalent Q.identification := Iff.rfl

/-- Once one lift is known, the other permissible permutations form its
left coset of the subgroup of permutations that lift on the source. -/
theorem Carries.iff_inv_mul {P : Realization.{u,v,w} k h} {Q : Realization.{u',v',w} k h}
    {σ : t.automorphisms} (e : P.Carries Q σ) (τ : t.automorphisms) :
    P.Carries Q τ ↔ P.Carries P (σ⁻¹ * τ) := by
  have b := (P.changeMarking_based_iff Q σ).mpr e
  change P.Carries Q τ ↔ P.Carries (P.changeMarking σ) τ
  rw [← changeMarking_based_iff,← changeMarking_based_iff]
  exact ⟨fun a => a.trans b.symm,fun a => a.trans b⟩

section
variable (E : P.C ≌ Q.C) [E.functor.Additive] [E.functor.Linear k] [E.functor.Monoidal]

/-- Read the permutation of simple labels induced by a tensor equivalence. -/
def labelPermutation : t.automorphisms :=
  ⟨(P.labels.trans (SimpleClass.equivOfEquivalence E)).trans Q.labels.symm,
    change_labels_mem ((categoryTable_of_equivalence (k := k) E P.labels).trans P.table_eq)
      Q.table_eq⟩

theorem labelPermutation_apply (i : Fin n) :
    Q.labels ((P.labelPermutation Q E).val i) =
      SimpleClass.equivOfEquivalence E (P.labels i) :=
  Q.labels.apply_symm_apply _

theorem labelPermutation_eq_iff (σ : t.automorphisms) :
    P.labelPermutation Q E = σ ↔
      ∀ i, Nonempty (E.functor.obj (P.labels i).rep ≅ (Q.labels (σ.val i)).rep) := by
  constructor
  · rintro rfl i
    rw [labelPermutation_apply]
    exact ⟨(SimpleClass.mapRepIso E.functor (P.labels i)).symm⟩
  · intro w
    refine Subtype.ext (Equiv.ext fun i => Q.labels.injective ?_)
    rw [labelPermutation_apply]
    exact SimpleClass.eq_of_nonempty_rep_iso
      ⟨SimpleClass.mapRepIso E.functor _ ≪≫ (w i).some⟩

theorem carries_labelPermutation : P.Carries Q (P.labelPermutation Q E) :=
  ⟨E,inferInstance,⟨inferInstance⟩,(P.labelPermutation_eq_iff Q E _).mp rfl⟩

end

theorem tensor_iff_exists_carries :
    IsTensorEquivalent k P.C Q.C ↔ ∃ σ, P.Carries Q σ := by
  constructor
  · intro hE
    obtain ⟨E,mon,add,lin⟩ := (isTensorEquivalent_iff _ _ _).mp hE
    exact ⟨_,P.carries_labelPermutation Q E⟩
  · rintro ⟨σ,w⟩
    exact ((P.changeMarking_based_iff Q σ).mpr w).tensor

/-- If every symmetry lifts on the source, an arbitrary tensor equivalence
can be adjusted to respect the labels, even across universes. -/
theorem based_iff_of_lift (lift : ∀ σ, P.Carries P σ) :
    P.identification.BasedEquivalent Q.identification ↔ IsTensorEquivalent k P.C Q.C := by
  refine ⟨fun b => b.tensor,fun a => ?_⟩
  obtain ⟨σ,e⟩ := (P.tensor_iff_exists_carries Q).mp a
  exact (P.carries_one_iff Q).mp ((e.iff_inv_mul 1).mpr (lift _))

end

variable (k h)

/-- Action on based equivalence classes of realizations. -/
def onMarkings (σ : t.automorphisms) :
    Quotient (markedSetoid.{u,v} k h) → Quotient (markedSetoid.{u,v} k h) :=
  Quotient.map (fun P => P.changeMarking σ) (fun P Q => P.changeMarking_congr Q σ)

instance markingAction :
    MulAction t.automorphisms (Quotient (markedSetoid.{u,v} k h)) where
  smul := onMarkings k h
  one_smul := by
    intro x
    induction x using Quotient.inductionOn with
    | _ P =>
      apply Quotient.sound
      exact Categorification.BasedEquivalent.refl P.identification
  mul_smul := by
    intro σ τ x
    induction x using Quotient.inductionOn with
    | _ P =>
      apply Quotient.sound
      exact Categorification.BasedEquivalent.refl (P.changeMarking (σ * τ)).identification

theorem onMarkings_eq_smul (σ : t.automorphisms) (x : Quotient (markedSetoid.{u,v} k h)) :
    onMarkings k h σ x = σ • x := rfl

@[simp] theorem smul_mk (σ : t.automorphisms) (P : Realization.{u,v,w} k h) :
    σ • Quotient.mk (markedSetoid k h) P = Quotient.mk _ (P.changeMarking σ) := rfl

theorem smul_mk_eq_iff_carries (P Q : Realization.{u,v,w} k h) (σ : t.automorphisms) :
    σ • Quotient.mk (markedSetoid k h) P = Quotient.mk _ Q ↔ P.Carries Q σ := by
  rw [smul_mk,Quotient.eq,markedSetoid_iff,changeMarking_based_iff]

/-- The stabilizer consists of precisely the label permutations that lift
to linear monoidal autoequivalences. -/
theorem mem_stabilizer_iff (P : Realization.{u,v,w} k h) (σ : t.automorphisms) :
    σ ∈ MulAction.stabilizer t.automorphisms (Quotient.mk (markedSetoid k h) P) ↔
      P.Carries P σ :=
  smul_mk_eq_iff_carries k h P P σ

/-- The permutations induced by equivalences between two fixed realizations
are parametrized by the stabilizer of the first whenever one such equivalence
has been specified. -/
def Carries.equivStabilizer {k : Type w} [Field k] [IsAlgClosed k] {h : t.Laws unit dual}
    {P : Realization.{u,v,w} k h} {Q : Realization.{u',v',w} k h} {σ : t.automorphisms}
    (e : P.Carries Q σ) :
    {τ // P.Carries Q τ} ≃ MulAction.stabilizer t.automorphisms
      (Quotient.mk (markedSetoid k h) P) :=
  (Equiv.mulLeft σ⁻¹).subtypeEquiv (fun τ =>
    (e.iff_inv_mul τ).trans (mem_stabilizer_iff k h P _).symm)

@[simp] theorem forgetMarking_smul (σ : t.automorphisms)
    (x : Quotient (markedSetoid.{u,v} k h)) :
    forgetMarking k h (σ • x) = forgetMarking k h x := by
  induction x using Quotient.inductionOn with
  | _ P =>
    apply Quotient.sound
    exact (tensorSetoid k h).refl P

/-- A tensor equivalence between realizations differs from a marked
equivalence by an automorphism of the fusion table. -/
theorem forgetMarking_eq_iff (x y : Quotient (markedSetoid.{u,v} k h)) :
    forgetMarking k h x = forgetMarking k h y ↔ ∃ σ : t.automorphisms, σ • x = y := by
  induction x, y using Quotient.inductionOn₂ with
  | _ P Q =>
    rw [forgetMarking_mk,forgetMarking_mk,Quotient.eq,tensorSetoid_iff,
      tensor_iff_exists_carries]
    exact exists_congr fun σ => (smul_mk_eq_iff_carries k h P Q σ).symm

/-- Forgetting labels is injective exactly when every table automorphism
can be realized by a tensor autoequivalence of every realization. -/
theorem forgetMarking_injective_iff :
    Function.Injective (forgetMarking.{u,v} k h) ↔
      ∀ (P : Realization.{u,v,w} k h) (σ : t.automorphisms), P.Carries P σ := by
  constructor
  · exact fun inj P σ => (smul_mk_eq_iff_carries k h P P σ).mp
      (inj (forgetMarking_smul k h σ _))
  · intro lift x y hxy
    obtain ⟨σ,rfl⟩ := (forgetMarking_eq_iff k h x y).mp hxy
    induction x using Quotient.inductionOn with
    | _ P => exact ((smul_mk_eq_iff_carries k h P P σ).mpr (lift P σ)).symm

/-- A criterion directly applicable to recognition theorems in which the same
invariant is complete for marked and unmarked equivalences. -/
theorem forgetMarking_injective_iff_based :
    Function.Injective (forgetMarking.{u,v} k h) ↔
      ∀ (P Q : Realization.{u,v,w} k h), (tensorSetoid k h).r P Q ↔
        P.identification.BasedEquivalent Q.identification := by
  constructor
  · intro inj P Q
    exact (tensorSetoid_iff P Q).trans
      (P.based_iff_of_lift Q ((forgetMarking_injective_iff k h).mp inj P)).symm
  · intro lift x y
    induction x,y using Quotient.inductionOn₂ with
    | _ P Q =>
      rw [forgetMarking_mk,forgetMarking_mk,Quotient.eq,Quotient.eq]
      exact (lift P Q).mp

end CatLib.FusionTable.Realization
