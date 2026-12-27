/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:27:18 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BimoduleRestriction
public import CatLib.FusionCategory.Grading.ProductComparison
public import CatLib.FusionCategory.Grading.PicardReassociationScale
public import CatLib.FusionCategory.Grading.PicardProductPullback
public import CatLib.TensorCategory.Module.ProductTargetCancel

/-!
# Pulling products and coherent reassociations back across a marking

An equivalence between the bases need not identify the regular bimodules
definitionally. Work with a chosen equivalence on each piece, including
one from the regular source to the restricted regular target.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory Limits FiniteSemisimpleBimoduleCategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G] {A B : Type (u+1)} [Category.{u} A] [Category.{u} B]
    [FusionCategory k A] [FusionCategory k B]
    (e : A ⥤ B) [e.Monoidal] [e.IsEquivalence] [e.Linear k]
    (P : PicardMultiplication k G A) (Q : PicardMultiplication k G B)

/-- A change of representatives over a monoidal equivalence of bases. -/
structure Rebase where
  J (g : G) : BimoduleCategoryEquivalence A A (P.piece g).carrier (rebase e (Q.piece g)).carrier
  change (g h : G) : BalancedBifunctor.PairChange (P.product g h).outer
    (rebaseProduct e (Q.product g h)).outer (J g).functor (J h).functor (J (g*h)).functor

namespace Rebase
variable {e P Q} (j : Rebase e P Q)

/-- The componentwise functors before and after comparing tensor products. -/
def map : P.ProductMap Q where
  F g := (j.J g).functor.toFunctor
  additive g := by
    let := preservesBinaryBiproducts_of_preservesBinaryCoproducts (j.J g).toEquivalence.functor
    exact (j.J g).toEquivalence.functor.additive_of_preservesBinaryBiproducts
  linear g := (P.piece g).functor_linear (rebase e (Q.piece g)) (j.J g).functor
  faithful g := inferInstanceAs (j.J g).toEquivalence.functor.Faithful
  i g h := BalancedBifunctor.forget.mapIso (j.change g h).i

def changeTo {g h l : G} (p : g*h = l) : BalancedBifunctor.PairChange
    (P.productTo p).outer (rebaseProduct e (Q.productTo p)).outer
    (j.J g).functor (j.J h).functor (j.J l).functor := by
  subst l
  exact j.change g h

theorem changeTo_app {g h l : G} (p : g*h = l) (m : (P.piece g).carrier) (n : (P.piece h).carrier) :
    (j.changeTo p).app m n = j.map.appTo p m n := by
  subst l
  rfl

/-- Pull back the actual natural isomorphism on triples. -/
def pull (a : Q.Reassociation) : P.Reassociation :=
  fun g h l => (j.change g h).pull (j.changeTo (mul_assoc g h l)) (j.change h l) (j.change g (h*l))
    (j.J (g*(h*l))).toEquivalence.fullyFaithfulFunctor (a g h l)

theorem pull_compatible {a : Q.Reassociation} (ha : Q.CompatibleReassociation a) :
    P.CompatibleReassociation (j.pull a) :=
  fun g h l => (j.change g h).pull_compatible (j.changeTo (mul_assoc g h l)) (j.change h l)
    (j.change g (h*l)) (j.J (g*(h*l))).toEquivalence.fullyFaithfulFunctor (a g h l)
    (rebase_reassociation e (Q.product g h) (Q.productTo (mul_assoc g h l)) (Q.product h l)
      (Q.product g (h*l)) (ha g h l))

theorem intertwines_pull (a : Q.Reassociation) : j.map.Intertwines (j.pull a) a := by
  intro g h l m n p
  have t := (j.change g h).pull_comm (j.changeTo (mul_assoc g h l)) (j.change h l)
    (j.change g (h*l)) (j.J (g*(h*l))).toEquivalence.fullyFaithfulFunctor (a g h l) m n p
  dsimp only [BalancedBifunctor.PairChange.lhsIso, BalancedBifunctor.PairChange.rhsIso,
    Iso.trans_hom, Functor.mapIso_hom] at t
  rw [j.changeTo_app,Category.assoc] at t
  exact t

/-- Faithfulness reflects all pentagon equations. -/
def coherent (a : Q.CoherentReassociation) : P.CoherentReassociation := by
  refine ⟨j.pull a.val, j.pull_compatible a.property.1,?_⟩
  intro Z X Y W
  exact (j.map.comparison _ _ (j.intertwines_pull a.val)).pentagon X Y W Z (a.property.2 _ _ _ _)


/-- At degree one the component equivalence is the given tensor functor
with its own tensorator on both sides. The indices carry the two equalities
of the neutral pieces with the regular bimodules. -/
inductive Regular (e : A ⥤ B) [e.Monoidal] [e.IsEquivalence] [e.Linear k] :
    ∀ (M : FiniteSemisimpleBimoduleCategory.{u+1,u} k A A)
      (N : FiniteSemisimpleBimoduleCategory.{u+1,u} k B B),
      BimoduleCategoryEquivalence A A M.carrier (rebase e N).carrier → Prop where
  | mk : Regular e (regular k A) (regular k B) (RestrictAction.regularEquivalence e)

abbrev IsMarked := Regular e (P.piece 1) (Q.piece 1) (j.J 1)

variable (e Q)

/-- Choose the actual regular source in degree one. All other pieces keep
the original category with both actions restricted along the marking. -/
private theorem choosePieces :
    ∃ M : G → FiniteSemisimpleBimoduleCategory.{u+1,u} k A A,
      ∃ J : ∀ g, BimoduleCategoryEquivalence A A (M g).carrier (rebase e (Q.piece g)).carrier,
        M 1 = regular k A ∧ Regular e (M 1) (Q.piece 1) (J 1) := by
  classical
  have aux (g : G) (N : FiniteSemisimpleBimoduleCategory.{u+1,u} k B B)
      (h : g = 1 → N = regular k B) :
      ∃ M : FiniteSemisimpleBimoduleCategory.{u+1,u} k A A,
        ∃ J : BimoduleCategoryEquivalence A A M.carrier (rebase e N).carrier,
          g = 1 → M = regular k A ∧ Regular e M N J := by
    by_cases hg : g = 1
    · have hn := h hg
      subst N
      exact ⟨_,_,fun _ => ⟨rfl,.mk⟩⟩
    · exact ⟨rebase e N,BimoduleCategoryEquivalence.refl A A _,fun h' => (hg h').elim⟩
  choose M J h using fun g => aux g (Q.piece g) (by rintro rfl; exact Q.one)
  exact ⟨M,J,h 1 rfl⟩

/-- Normalize the system on the prescribed base, keeping the original
pairings up to balanced bimodule isomorphism. -/
theorem exists_marked : ∃ (P : PicardMultiplication k G A) (j : Rebase e P Q), j.IsMarked := by
  obtain ⟨M,J,hM,hJ⟩ := choosePieces e Q
  let := fun g => (M g).functor_linear (rebase e (Q.piece g)) (J g).functor
  let := fun g => (rebase e (Q.piece g)).functor_linear (M g) (J g).symm.functor
  let T (g h : G) := (rebaseProduct e (Q.product g h)).ofSourceEquivalence (J g) (J h)
  let P : PicardMultiplication k G A :=
    ⟨M,hM,fun g h => (T g h).ofTargetEquivalence (J (g*h)).symm⟩
  have w (g h : G) := (T g h).ofTargetEquivalence_symm_cancel (J (g*h))
  exact ⟨P,⟨J, fun g h => ⟨(w g h).choose,(w g h).choose_spec⟩⟩,hJ⟩

end Rebase
end CatLib.PicardMultiplication
