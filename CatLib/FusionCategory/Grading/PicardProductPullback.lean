/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:36:47 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardProductIso
public import CatLib.TensorCategory.Module.TriplePullCoherence

/-! # Transport of reassociations along changes of multiplication systems

For a family of bimodule equivalences `J_g` and balanced tensorators
`J_(gh)(m ⊠ n) ≅ J_g(m) ⊠ J_h(n)`, the associator on the target
pulls back uniquely by full faithfulness. This preserves linearity and
the inner balancings, before requiring the pentagon.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.ProductIso
open CategoryTheory MonoidalCategory BalancedBifunctor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u
variable {k G : Type u} [Field k] [Group G] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    {P Q : PicardMultiplication k G C} (j : P.ProductIso Q)

/-- Package the tensorator at two degrees as a comparison of balanced pairings. -/
def change (g h : G) : PairChange (P.product g h).outer (Q.product g h).outer
    (j.J g).functor (j.J h).functor (j.J (g*h)).functor :=
  ⟨j.i g h, j.linear g h⟩

/-- Reindex the comparison on its output. -/
def changeTo {g h l : G} (e : g*h = l) :
    PairChange (P.productTo e).outer (Q.productTo e).outer
      (j.J g).functor (j.J h).functor (j.J l).functor := by
  subst l
  exact j.change g h

theorem changeTo_app {g h l : G} (e : g*h = l) (m : (P.piece g).carrier) (n : (P.piece h).carrier) :
    (j.changeTo e).app m n = j.appTo e m n := by
  subst l
  rfl

/-- The actual pullback natural isomorphisms on all triples of pieces. -/
def pull (a : Q.Reassociation) : P.Reassociation :=
  fun g h l => (j.change g h).pull (j.changeTo (mul_assoc g h l)) (j.change h l) (j.change g (h*l))
    (j.J (g*(h*l))).toEquivalence.fullyFaithfulFunctor (a g h l)

/-- Compatibility with both actions and both balancings is preserved. -/
theorem pull_compatible {a : Q.Reassociation} (ha : Q.CompatibleReassociation a) :
    P.CompatibleReassociation (j.pull a) :=
  fun g h l => (j.change g h).pull_compatible (j.changeTo (mul_assoc g h l)) (j.change h l)
    (j.change g (h*l)) (j.J (g*(h*l))).toEquivalence.fullyFaithfulFunctor (a g h l) (ha g h l)

/-- The associativity square of the tensorator holds by construction. -/
theorem intertwines_pull (a : Q.Reassociation) : j.Intertwines (j.pull a) a := by
  intro g h l m n p
  have e := (j.change g h).pull_comm (j.changeTo (mul_assoc g h l)) (j.change h l)
    (j.change g (h*l)) (j.J (g*(h*l))).toEquivalence.fullyFaithfulFunctor (a g h l) m n p
  dsimp only [PairChange.lhsIso, PairChange.rhsIso, Iso.trans_hom, Functor.mapIso_hom] at e
  rw [j.changeTo_app,Category.assoc] at e
  exact e

/-- Pull back a compatible reassociation along a tensorator. -/
theorem exists_pull {a : Q.Reassociation} (ha : Q.CompatibleReassociation a) :
    ∃ b : P.Reassociation, P.CompatibleReassociation b ∧ j.Intertwines b a :=
  ⟨j.pull a, j.pull_compatible ha, j.intertwines_pull a⟩

/-- The intertwining equation already determines the pulled reassociation. -/
theorem pull_unique {a : Q.Reassociation} {b : P.Reassociation} (h : j.Intertwines b a) :
    b = j.pull a := by
  funext g i l
  apply Iso.ext
  ext ⟨m,n,p⟩
  apply (j.J (g*(i*l))).toEquivalence.fullyFaithfulFunctor.map_injective
  exact (cancel_mono _).mp ((h g i l m n p).trans (j.intertwines_pull a g i l m n p).symm)

end CatLib.PicardMultiplication.ProductIso
