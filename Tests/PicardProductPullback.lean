/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:37:11 +08:00
-/
import CatLib.FusionCategory.Grading.PicardProductPullback

/-! # Transport of associativity along degreewise bimodule equivalences -/

open CategoryTheory CatLib CatLib.PicardMultiplication
universe u
variable {k G : Type u} [Field k] [Group G] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    {P Q : PicardMultiplication k G C} (j : P.ProductIso Q)

example (a : Q.Reassociation) (ha : Q.CompatibleReassociation a) :
    ∃! b : P.Reassociation, P.CompatibleReassociation b ∧ j.Intertwines b a :=
  ⟨j.pull a, ⟨j.pull_compatible ha, j.intertwines_pull a⟩, fun _ h => j.pull_unique h.2⟩

example (J : ∀ g : G, BimoduleCategoryEquivalence C C (P.piece g).carrier (Q.piece g).carrier)
    (h : letI := fun g => (P.piece g).functor_linear (Q.piece g) (J g).functor
         ∀ g l, ((P.product g l).ofTargetEquivalence (J (g*l))).IsEquivalent
           ((Q.product g l).ofSourceEquivalence (J g) (J l)))
    (a : Q.Reassociation) (ha : Q.CompatibleReassociation a) :
    ∃ b : P.Reassociation, P.CompatibleReassociation b := by
  let q : P.ProductIso Q := ProductIso.ofEquivalent J h
  exact ⟨_, q.pull_compatible ha⟩

#print axioms BalancedBifunctor.PairChange.lhs_left
#print axioms BalancedBifunctor.PairChange.rhs_right
#print axioms BalancedBifunctor.PairChange.rhs_balance₁
#print axioms BalancedBifunctor.PairChange.lhs_balance₂
#print axioms BalancedBifunctor.PairChange.pull
#print axioms BalancedBifunctor.PairChange.pull_compatible
#print axioms ProductIso.ofEquivalent
#print axioms ProductIso.pull
#print axioms ProductIso.exists_pull
#print axioms ProductIso.pull_unique
