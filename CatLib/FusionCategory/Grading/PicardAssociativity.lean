/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:49:29 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardTripleComparison
public import CatLib.FusionCategory.Grading.PicardTransport
public import CatLib.TensorCategory.Module.TripleTarget

/-!
# The third obstruction and balanced reassociation

A bimodule reassociation implies that the two central translations coincide.
Conversely, for two realizations of the same universal triple pairing, an
autoequivalence of the target comparing them becomes trivial exactly when
these translations agree. This criterion only uses the two balances and
the outer actions. The pentagon is a separate fourth obstruction.

See Etingof–Nikshych–Ostrik, *Fusion categories and homotopy theory*, §8.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory BraidedAutEquivClass
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] (P : PicardMultiplication k G C)

variable {P} {a : P.Reassociation}

/-- A balanced bimodule reassociation implies coherence of the central translations. -/
theorem CompatibleReassociation.coherentTranslations (r : P.CompatibleReassociation a) :
    P.CoherentTranslations := by
  intro g h l
  let := (P.hasInverse (g*(h*l))).rightActionDual_isEquivalence
  exact (P.product g h).preservedBy_reassociation (P.productTo (mul_assoc g h l)) (P.product h l)
    (P.product g (h*l)) (P.translationFor g) (P.translationFor h) (P.translationFor l)
    (.refl C C (P.piece (g*(h*l))).carrier) (a g h l) (r g h l).postcompose_id

/-- The central condition trivializes the change of target in every triple.
The resulting natural isomorphisms still respect the four original squares. -/
theorem HasTripleComparisons.exists_compatibleReassociation (q : P.HasTripleComparisons)
    (r : P.CoherentTranslations) : ∃ a : P.Reassociation, P.CompatibleReassociation a := by
  suffices ∀ g h l, ∃ i : P.tripleLeft g h l ≅ P.tripleRight g h l,
      BalancedBifunctor.IsReassociation (P.product g h).outer
        (P.productTo (mul_assoc g h l)).outer (P.product h l).outer
        (P.product g (h*l)).outer i by
    choose i hi using this
    exact ⟨i,hi⟩
  intro g h l
  obtain ⟨J,α,w⟩ := q g h l
  let := (P.hasInverse (g*(h*l))).rightActionDual_isEquivalence
  have hJ : (P.leftTranslation g h l).PreservedBy (P.rightTranslation g h l) J.functor :=
    (P.product g h).preservedBy_reassociation (P.productTo (mul_assoc g h l)) (P.product h l)
      (P.product g (h*l)) (P.translationFor g) (P.translationFor h) (P.translationFor l) J α w
  obtain ⟨i⟩ := (P.hasInverse (g*(h*l))).translation_equivalence_unique
    (T := .refl C C _) (U := J) (r g h l) hJ
  exact ⟨_, w.removeTarget i⟩

/-- For fixed realizing products, associativity of center maps is equivalent
to the existence of a balanced reassociation of the homogeneous products. -/
theorem RealizesComparisons.associative_iff_reassociation
    {t : P.centerRepresentatives.Comparisons} (w : P.RealizesComparisons t)
    (q : P.HasTripleComparisons) :
    t.Associative ↔ ∃ a : P.Reassociation, P.CompatibleReassociation a :=
  w.associative_iff.trans ⟨q.exists_compatibleReassociation,
    fun ⟨_,r⟩ => r.coherentTranslations⟩

/-- If `O₃ = 0`, one can choose pairings and balanced reassociation maps
on the original bimodules whenever the iterated pairings are universal. -/
theorem exists_reassociation_of_obstruction₃_eq_zero (P : PicardMultiplication k G C)
    (q : ∀ t, (P.realizing t).HasTripleComparisons) (h : P.obstruction₃ = 0) :
    ∃ (t : P.centerRepresentatives.Comparisons) (a : (P.realizing t).Reassociation),
      (P.realizing t).CompatibleReassociation a := by
  obtain ⟨t,ht⟩ := P.obstruction₃_eq_zero_iff.mp h
  exact ⟨t, ((P.realizing_spec t).associative_iff_reassociation (q t)).mp ht⟩

end CatLib.PicardMultiplication
