/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:45:12 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.MarkingStabilizer
public import CatLib.Classification.ModelClasses

/-! # Lifting label permutations from a complete invariant

A tensor invariant remains complete for marked equivalence precisely
when every table automorphism lifts. In the other direction a marked
invariant tests lifts one permutation at a time. A compatible description
of the unmarked invariant identifies each fiber with its parameter set.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionTable FusionTable.Realization
universe u v w
set_option backward.isDefEq.respectTransparency false

variable {k : Type w} [Field k] [IsAlgClosed k] {n : ℕ} {t : FusionTable n}
    {unit dual} {h : t.Laws unit dual}

namespace FusionTable.Realization

/-- Recognition of based equivalence from tensor equivalence is enough
to lift all table automorphisms, even without a parameter space. -/
theorem labelHom_surjective_of_based
    (recognize : ∀ P Q : Realization.{u,v,w} k h, (tensorSetoid k h).r P Q ↔
      P.identification.BasedEquivalent Q.identification)
    (P : Realization.{u,v,w} k h) : Function.Surjective P.labelHom :=
  (forgetMarking_injective_iff_labelHom_surjective k h).mp
    ((forgetMarking_injective_iff_based k h).mpr recognize) P

theorem labelHom_surjective_iff_card_fiber (P : Realization.{u,v,w} k h) :
    Function.Surjective P.labelHom ↔
      Nat.card {x // forgetMarking k h x = Quotient.mk (tensorSetoid k h) P} = 1 :=
  P.labelHom_surjective_iff.trans (card_fiber_eq_one_iff k h P).symm

end FusionTable.Realization

namespace ClassifiedBy

variable {I : Type*} {f : Realization.{u,v,w} k h → I} {valid : I → Prop}

/-- Exactly when a complete tensor invariant is also a complete marked invariant. -/
theorem withMarkings_iff (H : ClassifiedBy (tensorSetoid k h) f valid) :
    ClassifiedBy (markedSetoid k h) f valid ↔
      ∀ P : Realization.{u,v,w} k h, Function.Surjective P.labelHom := by
  rw [← forgetMarking_injective_iff_labelHom_surjective,forgetMarking_injective_iff_based]
  constructor
  · intro M P Q
    exact (H.equiv_iff P Q).trans (M.equiv_iff P Q).symm
  · intro eq
    exact ⟨H.exists_iff,fun P Q => (eq P Q).symm.trans (H.equiv_iff P Q)⟩

section
variable (M : ClassifiedBy (markedSetoid k h) f valid)
    (P Q : Realization.{u,v,w} k h)
include M

/-- A marked invariant tests whether a specified permutation lifts. -/
theorem carries_iff (σ : t.automorphisms) :
    P.Carries Q σ ↔ f (P.changeMarking σ) = f Q :=
  (smul_mk_eq_iff_carries k h P Q σ).symm.trans (M.classOf_eq_iff (P.changeMarking σ) Q)

theorem mem_labelHom_range_iff (σ : t.automorphisms) :
    σ ∈ P.labelHom.range ↔ f (P.changeMarking σ) = f P := by
  rw [P.labelHom_range,mem_stabilizer_iff,M.carries_iff]

/-- Forgetting a marking takes the invariant modulo the relabelings. -/
theorem tensor_iff_changeMarking :
    (tensorSetoid k h).r P Q ↔ ∃ σ, f (P.changeMarking σ) = f Q :=
  (tensorSetoid_iff P Q).trans
    ((P.tensor_iff_exists_carries Q).trans (exists_congr (M.carries_iff P Q)))

end

variable {J A : Type*} {g : Realization.{u,v,w} k h → J}
    (M : ClassifiedBy (markedSetoid k h) f (fun _ => True))
    (T : ClassifiedBy (tensorSetoid k h) g (fun _ => True))

/-- Identify the markings over a prescribed tensor class using any convenient
coordinates on the marked invariant, without choosing a representative. -/
def markingFiberEquiv (x : Quotient (tensorSetoid.{u,v} k h)) (e : I ≃ A) (r : A → Prop)
    (test : ∀ P, r (e (f P)) ↔ g P = T.labelsEquiv x) :
    {y // forgetMarking k h y = x} ≃ {a // r a} :=
  (M.labelsEquiv.trans e).subtypeEquiv fun y => by
    induction y using Quotient.inductionOn with
    | _ P => exact T.labelsEquiv.injective.eq_iff.symm.trans (test P).symm

end ClassifiedBy
end CatLib
