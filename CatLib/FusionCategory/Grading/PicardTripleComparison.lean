/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:48:37 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardTriple
public import CatLib.TensorCategory.Module.BimoduleTensorTarget

/-!
# Comparing the universal targets of iterated products

A comparison of the two iterated products is allowed to change their
common target `M_(g(hl))` by a bimodule autoequivalence `J`. The
isomorphism `J((m ⊠ n) ⊠ p) ≅ m ⊠ (n ⊠ p)` must respect the two
actions and the two balancings. No trivialization of `J` is specified.
-/

@[expose] public section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)} [Category.{u} B]
    [FusionCategory k B] (P : PicardMultiplication k G B)

/-- The two iterated balanced products represent the same pairing after
a possible bimodule equivalence of the target. -/
def HasTripleComparisons : Prop :=
  ∀ g h l, ∃ (J : BimoduleCategoryEquivalence B B (P.piece (g*(h*l))).carrier
      (P.piece (g*(h*l))).carrier)
    (α : P.tripleLeft g h l ⋙ J.functor.toFunctor ≅ P.tripleRight g h l),
    BalancedBifunctor.IsReassociation (P.product g h).outer
      ((P.productTo (mul_assoc g h l)).outer.postcompose J.functor)
      (P.product h l).outer (P.product g (h*l)).outer α

end CatLib.PicardMultiplication
