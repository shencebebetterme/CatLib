/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:27:11 +08:00
-/
module

public import CatLib.Classification.ForgetEquivalence
public import CatLib.Classification.InvariantEquivalence
public import CatLib.NumberTheory.PrimitiveRootCount

/-! # Complete invariants from ribbon twists

When the underlying categories have at most one pivotal structure, a
complete ribbon invariant can be computed with any choice of ribbon
structure on each braiding. The induced bijection on classes is the
actual forgetful map. For primitive root labels the cardinality follows
from Euler's totient, independently of the chosen invariant.
-/

@[expose] public section
namespace CatLib.ClassifiedBy
open CategoryTheory FusionTable
set_option backward.isDefEq.respectTransparency false
universe u v w

/-- Lift each braiding and read off the complete ribbon invariant.
No compatibility of the chosen lifts with equivalences is needed. -/
theorem braided_of_unique_pivot {k : Type w} [Field k] {n : ℕ}
    {t : FusionTable n} {e d} {l : t.Laws e d}
    {I : Type*} {f : RibbonRealization.{u,v,w} k l → I} {P : I → Prop}
    (h : ClassifiedBy (RibbonRealization.ribbonSetoid k l) f P)
    (lift : ∀ B : BraidedRealization.{u,v,w} k l, RibbonStructure B.C)
    (pivot : ∀ X : Realization.{u,v,w} k l, Subsingleton (PivotalStructure X.C)) :
    ClassifiedBy (BraidedRealization.braidedSetoid k l) (fun B => f ⟨B,lift B⟩) P := by
  let q := RibbonRealization.forgetEquivOfUniquePivot k l (fun B => ⟨lift B⟩) pivot
  refine ofEquiv (q.symm.trans h.classesEquiv) ?_
  intro B
  have u : q.symm (Quotient.mk _ B) = Quotient.mk _ ⟨B,lift B⟩ := q.symm_apply_eq.mpr rfl
  rw [Equiv.trans_apply,u,h.classesEquiv_mk]

/-- A primitive-root-valued complete invariant counts classes without
enumerating representatives. -/
theorem card_primitiveRoots {X : Type*} {s : Setoid X} {f : X → ℂ} {n : ℕ} [NeZero n]
    (h : ClassifiedBy s f (fun z => IsPrimitiveRoot z n)) :
    Nat.card (Quotient s) = n.totient :=
  (Nat.card_congr h.classesEquiv).trans (Complex.natCard_isPrimitiveRoot n)

end CatLib.ClassifiedBy
