/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:19:53 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.BraidedMarking
public import CatLib.Modular.TwistComparison

/-! # Markings on ribbon realizations

For a prescribed permutation, lifting it to a ribbon equivalence means
lifting it to a braided equivalence and matching the simple twists.
This description also works for degenerate braidings.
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
open FusionCenter

namespace RibbonRealization

section
variable (P : RibbonRealization.{u,v,w} k h) (Q : RibbonRealization.{u',v',w} k h)

/-- Change the numbering and keep the chosen ribbon structure. -/
def changeMarking (σ : t.automorphisms) : RibbonRealization.{u,v,w} k h :=
  ⟨P.toBraidedRealization.changeMarking σ,P.ribbon⟩

/-- The twists in the specified order. -/
def twists (i : Fin n) : k := twistScalar k P.ribbon (P.labels i)

/-- A lift of a permutation to the underlying braided categories together
with the necessary and sufficient equalities of twist scalars. -/
def Carries (σ : t.automorphisms) : Prop :=
  P.toBraidedRealization.Carries Q.toBraidedRealization σ ∧
    ∀ i, P.twists i = Q.twists (σ.val i)

/-- The same functor respects the twist on every object. -/
theorem carries_iff_labels (σ : t.automorphisms) :
    P.Carries Q σ ↔ ∃ E : LinearBraidedEquivalence k P.C Q.C,
      PreservesTwist E.equiv.functor P.ribbon.θ Q.ribbon.θ ∧
      ∀ i, SimpleClass.equivOfEquivalence E.equiv (P.labels i) = Q.labels (σ.val i) := by
  rw [Carries,BraidedRealization.carries_iff_labels]
  constructor
  · rintro ⟨⟨E,m⟩,w⟩
    refine ⟨E,(E.preservesTwist_iff_scalars P.ribbon Q.ribbon).mpr ?_,m⟩
    intro i
    obtain ⟨j,rfl⟩ := P.labels.surjective i
    rw [m j]
    exact w j
  · rintro ⟨E,w,m⟩
    refine ⟨⟨E,m⟩,fun i => ?_⟩
    have e := (E.preservesTwist_iff_scalars P.ribbon Q.ribbon).mp w (P.labels i)
    rw [m] at e
    exact e

theorem changeMarking_iff (σ : t.automorphisms) :
    (P.changeMarking σ).Carries Q 1 ↔ P.Carries Q σ := by
  refine and_congr (P.toBraidedRealization.changeMarking_iff Q.toBraidedRealization σ) ?_
  change (∀ i, P.twists (σ.val.symm i) = Q.twists i) ↔ _
  rw [σ.val.surjective.forall]
  simp only [Equiv.symm_apply_apply]

theorem ribbon_iff_exists_carries :
    P.ribbon.EquivalentOver k Q.ribbon ↔ ∃ σ, P.Carries Q σ := by
  constructor
  · rintro ⟨E,w⟩
    let σ := P.toRealization.labelPermutation Q.toRealization E.equiv
    exact ⟨σ,(P.carries_iff_labels Q σ).mpr ⟨E,w,fun i =>
      (P.toRealization.labelPermutation_apply Q.toRealization E.equiv i).symm⟩⟩
  · rintro ⟨σ,b⟩
    obtain ⟨E,w,_⟩ := (P.carries_iff_labels Q σ).mp b
    exact ⟨E,w⟩

end

variable (k h)

def markedSetoid : Setoid (RibbonRealization.{u,v,w} k h) where
  r P Q := P.Carries Q 1
  iseqv := by
    let s := BraidedRealization.markedSetoid.{u,v} k h
    constructor
    · intro P
      exact ⟨s.refl P.toBraidedRealization,fun _ => rfl⟩
    · rintro P Q ⟨e,a⟩
      exact ⟨s.symm e,fun i => (a i).symm⟩
    · rintro P Q R ⟨e,a⟩ ⟨f,b⟩
      exact ⟨s.trans e f,fun i => (a i).trans (b i)⟩

def markings : MarkingFamily t.automorphisms (ribbonSetoid.{u,v} k h) where
  marked := markedSetoid k h
  change := changeMarking
  change_congr P Q σ e :=
    ⟨(BraidedRealization.markings k h).change_congr P.toBraidedRealization
      Q.toBraidedRealization σ e.1,fun i => e.2 (σ.val.symm i)⟩
  change_one P := (markedSetoid k h).refl P
  change_mul P σ τ := (markedSetoid k h).refl (P.changeMarking (σ * τ))
  forget_iff P Q := (P.ribbon_iff_exists_carries Q).trans
    (exists_congr fun σ => (P.changeMarking_iff Q σ).symm)

instance markingAction : MulAction t.automorphisms (Quotient (markedSetoid.{u,v} k h)) :=
  (markings k h).action

abbrev forgetMarking : Quotient (markedSetoid.{u,v} k h) → Quotient (ribbonSetoid.{u,v} k h) :=
  (markings k h).forget

theorem markingProjection :
    IsOrbitProjection t.automorphisms (forgetMarking.{u,v} k h) :=
  (markings k h).projection

theorem smul_mk_eq_iff_carries (P Q : RibbonRealization.{u,v,w} k h)
    (σ : t.automorphisms) :
    σ • Quotient.mk (markedSetoid k h) P = Quotient.mk _ Q ↔ P.Carries Q σ :=
  Quotient.eq.trans (P.changeMarking_iff Q σ)

theorem forgetMarking_injective_iff :
    Function.Injective (forgetMarking.{u,v} k h) ↔
      ∀ (P : RibbonRealization.{u,v,w} k h) σ, P.Carries P σ :=
  (markings k h).forget_injective_iff.trans
    (forall_congr' fun P => forall_congr' fun σ => P.changeMarking_iff P σ)

/-- Preserve the numbering when forgetting the twist. -/
def forgetMarkedRibbon :
    Quotient (markedSetoid.{u,v} k h) → Quotient (BraidedRealization.markedSetoid.{u,v} k h) :=
  Quotient.map toBraidedRealization (fun _ _ e => e.1)

theorem forgetMarkedRibbon_smul (σ : t.automorphisms) (x : Quotient (markedSetoid.{u,v} k h)) :
    forgetMarkedRibbon k h (σ • x) = σ • forgetMarkedRibbon k h x := by
  obtain ⟨P,rfl⟩ := Quotient.exists_rep x
  rfl

theorem forgetRibbon_forgetMarking (x : Quotient (markedSetoid.{u,v} k h)) :
    forgetRibbon k h (forgetMarking k h x) =
      BraidedRealization.forgetMarking k h (forgetMarkedRibbon k h x) := by
  obtain ⟨P,rfl⟩ := Quotient.exists_rep x
  rfl

end RibbonRealization
end CatLib.FusionTable
