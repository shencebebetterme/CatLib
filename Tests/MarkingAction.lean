/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:08:04 +08:00
-/
module

import CatLib.FusionCategory.Grothendieck.MarkingStabilizer

/-! # Label permutations, tensor autoequivalences and the forgetful map -/

noncomputable section
open CatLib CategoryTheory CatLib.FusionTable CatLib.FusionTable.Realization
universe u v w u' v'
variable (k : Type w) [Field k] [IsAlgClosed k]
    {n : ℕ} {t : FusionTable n} {unit dual} (h : t.Laws unit dual)

example (x y : Quotient (markedSetoid.{u,v} k h)) :
    forgetMarking k h x = forgetMarking k h y ↔
      ∃ σ : t.automorphisms, onMarkings k h σ x = y :=
  forgetMarking_eq_iff k h x y

example (P Q : Realization.{u,v,w} k h) (σ : t.automorphisms) :
    σ • Quotient.mk (markedSetoid k h) P = Quotient.mk _ Q ↔
      ∃ E : P.C ≌ Q.C, E.functor.Linear k ∧ Nonempty E.functor.Monoidal ∧
        ∀ i, Nonempty (E.functor.obj (P.labels i).rep ≅ (Q.labels (σ.val i)).rep) :=
  smul_mk_eq_iff_carries k h P Q σ

example (P : Realization.{u,v,w} k h) (Q : Realization.{u',v',w} k h)
    (E : P.C ≌ Q.C) [E.functor.Additive] [E.functor.Linear k] [E.functor.Monoidal] :
    {σ // P.Carries Q σ} ≃ MulAction.stabilizer t.automorphisms
      (Quotient.mk (markedSetoid k h) P) :=
  (P.carries_labelPermutation Q E).equivStabilizer

example (trivial : t.HasTrivialAutomorphisms) :
    Function.Bijective (forgetMarking.{u,v} k h) := by
  refine ⟨(forgetMarking_injective_iff_based k h).mpr ?_,forgetMarking_surjective k h⟩
  intro P Q
  exact (tensorSetoid_iff P Q).trans (h.based_iff P.identification Q.identification trivial).symm

example (recognize : ∀ P Q : Realization.{u,v,w} k h, (tensorSetoid k h).r P Q ↔
    P.identification.BasedEquivalent Q.identification) (P : Realization.{u,v,w} k h) :
    Function.Surjective P.labelHom :=
  (forgetMarking_injective_iff_labelHom_surjective k h).mp
    ((forgetMarking_injective_iff_based k h).mpr recognize) P

example (P : Realization.{u,v,w} k h) :
    Nat.card {y // forgetMarking k h y = Quotient.mk (tensorSetoid k h) P} *
      Nat.card P.labelHom.range = Nat.card t.automorphisms := by
  rw [P.card_fiber_eq_labelHom_index,Subgroup.index_mul_card]

#print axioms Realization.markingAction
#print axioms Realization.forgetMarking_eq_iff
#print axioms Realization.forgetMarking_injective_iff
#print axioms Realization.orbitsEquivTensor
#print axioms Realization.card_fiber_eq_index
#print axioms Realization.count_tensor
#print axioms Realization.labelHom_range
#print axioms Realization.quotientKerEquivStabilizer
