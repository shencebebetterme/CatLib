/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:27:26 +08:00
-/
import CatLib.TwoCategory.Local.RankComparison

/-! Universe and axiom checks for products and rank comparison. -/

open CategoryTheory CategoryTheory.Limits CatLib CatLib.TwoCategory
universe u

example (k : Type u) [Field k] [IsAlgClosed k] (A B : TwoVect.{u+1,u+1} k)
    (h : TwoVect.rank A = TwoVect.rank B) : Nonempty (Bicategory.Equivalence A B) :=
  TwoVect.equivalent_of_rank_eq A B h

example (k : Type u) [Field k] (C : Type (u+1)) [Category.{u+1} C]
    [FusionCategory k C] [Subsingleton (SimpleClass C)] (n : ℕ)
    [HasZeroMorphisms (Fin n → C)] : Nat.card (SimpleClass (Fin n → C)) = n :=
  TwoVect.card_simpleClass_fin k C n

#print axioms TwoVect.equivalent_of_simpleEquiv
#print axioms TwoVect.equivalent_of_rank_eq
#print axioms TwoVect.simpleClassPiEquiv
#print axioms TwoVect.card_simpleClass_pi
#print axioms TwoVect.card_simpleClass_fin
