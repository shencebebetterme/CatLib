/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:17:28 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.MarkingFamily
public import CatLib.FusionCategory.Grothendieck.MarkingAction
public import CatLib.FusionCategory.Grothendieck.ForgetRealization

/-! # Markings on braided realizations

The induced permutation is computed by the underlying tensor equivalence.
Braided equivalence classes form the orbit quotient of the marked classes.
Forgetting the braiding is equivariant on the marked quotients.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open CategoryTheory TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u v w u' v'

variable {k : Type w} [Field k] [IsAlgClosed k]
  {n : ℕ} {t : FusionTable n} {unit dual} {h : t.Laws unit dual}

namespace BraidedRealization

section
variable (P : BraidedRealization.{u,v,w} k h) (Q : BraidedRealization.{u',v',w} k h)

/-- The same braided category with the indicated change of numbering. -/
def changeMarking (σ : t.automorphisms) : BraidedRealization.{u,v,w} k h :=
  .mk (P.toRealization.changeMarking σ) (braiding := P.braiding)

/-- A prescribed permutation of labels lifted by a braided equivalence. -/
def Carries (σ : t.automorphisms) : Prop :=
  ∃ E : LinearBraidedEquivalence k P.C Q.C,
    ∀ i, Nonempty (E.equiv.functor.obj (P.labels i).rep ≅ (Q.labels (σ.val i)).rep)

theorem carries_iff_labels (σ : t.automorphisms) :
    P.Carries Q σ ↔ ∃ E : LinearBraidedEquivalence k P.C Q.C,
      ∀ i, SimpleClass.equivOfEquivalence E.equiv (P.labels i) = Q.labels (σ.val i) := by
  refine exists_congr fun E => ?_
  rw [← P.toRealization.labelPermutation_eq_iff Q.toRealization E.equiv]
  constructor
  · rintro rfl i
    exact (P.toRealization.labelPermutation_apply Q.toRealization E.equiv i).symm
  · intro eq
    refine Subtype.ext (Equiv.ext fun i => Q.labels.injective ?_)
    exact (P.toRealization.labelPermutation_apply Q.toRealization E.equiv i).trans (eq i)

theorem changeMarking_iff (σ : t.automorphisms) :
    (P.changeMarking σ).Carries Q 1 ↔ P.Carries Q σ := by
  refine exists_congr fun E => ?_
  constructor
  · intro e i
    have a : Nonempty (E.equiv.functor.obj (P.labels (σ.val.symm (σ.val i))).rep ≅
      (Q.labels (σ.val i)).rep) := e (σ.val i)
    rwa [Equiv.symm_apply_apply] at a
  · intro e i
    have a := e (σ.val.symm i)
    rwa [Equiv.apply_symm_apply] at a

theorem braided_iff_exists_carries :
    Nonempty (LinearBraidedEquivalence k P.C Q.C) ↔ ∃ σ, P.Carries Q σ := by
  refine ⟨fun ⟨E⟩ => ?_,fun ⟨_,E,_⟩ => ⟨E⟩⟩
  exact ⟨P.toRealization.labelPermutation Q.toRealization E.equiv,E,
    (P.toRealization.labelPermutation_eq_iff Q.toRealization E.equiv _).mp rfl⟩

end

variable (k h)

/-- Require that the same braided equivalence identify all chosen labels. -/
def markedSetoid : Setoid (BraidedRealization.{u,v,w} k h) where
  r P Q := P.Carries Q 1
  iseqv := by
    constructor
    · intro P
      exact ⟨LinearBraidedEquivalence.refl,fun _ => ⟨Iso.refl _⟩⟩
    · rintro P Q ⟨E,e⟩
      exact ⟨E.symm,fun i => ⟨E.equiv.inverse.mapIso (e i).some.symm ≪≫
        (E.equiv.unitIso.app _).symm⟩⟩
    · rintro P Q R ⟨E,e⟩ ⟨F,f⟩
      exact ⟨E.trans F,fun i => ⟨F.equiv.functor.mapIso (e i).some ≪≫ (f i).some⟩⟩

def markings : MarkingFamily t.automorphisms (braidedSetoid.{u,v} k h) where
  marked := markedSetoid k h
  change := changeMarking
  change_congr := by
    rintro P Q σ ⟨E,e⟩
    exact ⟨E,fun i => e (σ.val.symm i)⟩
  change_one P := (markedSetoid k h).refl P
  change_mul P σ τ := (markedSetoid k h).refl (P.changeMarking (σ * τ))
  forget_iff P Q := (P.braided_iff_exists_carries Q).trans
    (exists_congr fun σ => (P.changeMarking_iff Q σ).symm)

instance markingAction :
    MulAction t.automorphisms (Quotient (markedSetoid.{u,v} k h)) :=
  (markings k h).action

abbrev forgetMarking : Quotient (markedSetoid.{u,v} k h) → Quotient (braidedSetoid.{u,v} k h) :=
  (markings k h).forget

/-- In particular all fibers are finite and their sizes are stabilizer indices. -/
theorem markingProjection :
    IsOrbitProjection t.automorphisms (forgetMarking.{u,v} k h) :=
  (markings k h).projection

theorem smul_mk_eq_iff_carries (P Q : BraidedRealization.{u,v,w} k h)
    (σ : t.automorphisms) :
    σ • Quotient.mk (markedSetoid k h) P = Quotient.mk _ Q ↔ P.Carries Q σ :=
  Quotient.eq.trans (P.changeMarking_iff Q σ)

theorem forgetMarking_injective_iff :
    Function.Injective (forgetMarking.{u,v} k h) ↔
      ∀ (P : BraidedRealization.{u,v,w} k h) σ, P.Carries P σ :=
  (markings k h).forget_injective_iff.trans
    (forall_congr' fun P => forall_congr' fun σ => P.changeMarking_iff P σ)

/-- Forget the braiding while retaining the same numbering of simples. -/
def forgetMarkedBraiding :
    Quotient (markedSetoid.{u,v} k h) → Quotient (Realization.markedSetoid.{u,v} k h) :=
  Quotient.map toRealization (fun _ _ ⟨E,e⟩ => ⟨E.equiv,E.linear,⟨inferInstance⟩,e⟩)

theorem forgetMarkedBraiding_smul (σ : t.automorphisms) (x : Quotient (markedSetoid.{u,v} k h)) :
    forgetMarkedBraiding k h (σ • x) = σ • forgetMarkedBraiding k h x := by
  obtain ⟨P,rfl⟩ := Quotient.exists_rep x
  rfl

theorem forgetBraiding_forgetMarking (x : Quotient (markedSetoid.{u,v} k h)) :
    forgetBraiding k h (forgetMarking k h x) =
      Realization.forgetMarking k h (forgetMarkedBraiding k h x) := by
  obtain ⟨P,rfl⟩ := Quotient.exists_rep x
  rfl

end BraidedRealization
end CatLib.FusionTable
