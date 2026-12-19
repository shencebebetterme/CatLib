/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:57:34 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeVectorDual
public import CatLib.CategoryTheory.Abelian.DualYonedaAdjunction

/-! # Adjoint comparison on balanced scalar probes -/

@[expose] public section
noncomputable section
namespace CatLib.vectorRestriction
open CategoryTheory MonoidalCategory Limits Opposite
open scoped CategoryTheory.Prod MonoidalRightAction MonoidalLeftAction
set_option maxHeartbeats 650000
universe v
variable {k : Type v} [Field k] {A B M N : Type*} [Category* A]
    [Category.{v} B] [Category.{v} M] [Category.{v} N]
    [MonoidalCategory A] [MonoidalRightAction A B] [MonoidalLeftAction A M]
    [Abelian B] [Linear k B] [FiniteAbelianCategory k B]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
variable {P : Type*} [Category.{v} P] [Abelian P] [Linear k P] [FiniteAbelianCategory k P]
    (S : RightExactBalancedFunctor A B M P k)
    (T : RightExactBalancedFunctor A B M N k)
    {L : P ⥤ N} {R : N ⥤ P} [L.Additive] [L.Linear k] (a : L ⊣ R)
    (e : S.obj.postcompose L ≅ T.obj)
open FiniteVectorDual BalancedBifunctor
set_option backward.isDefEq.respectTransparency false

/-- A map of pairings acts on a probe by the opposite of its right adjoint. -/
def comparisonAt (X : N) :
    T.obj.postcompose (probe k X) ≅ S.obj.postcompose (probe k (R.obj X)) :=
  (postcomposition (probe k X)).mapIso e.symm ≪≫
    (S.obj.restrict _).mapIso (probeAdjunction a X)

omit [FiniteAbelianCategory k B] [FiniteAbelianCategory k M]
    [FiniteAbelianCategory k N] [FiniteAbelianCategory k P] in
theorem comparisonAt_natural {X Y : N} (f : Y ⟶ X) :
    (T.obj.restrict _).map (probeMap k f) ≫ (comparisonAt S T a e Y).hom =
      (comparisonAt S T a e X).hom ≫ (S.obj.restrict _).map (probeMap k (R.map f)) := by
  apply Hom.ext
  ext b : 2
  let u := e.inv.hom.app b
  let p := S.obj.toFunctor.obj b
  change (probeMap k f).app _ ≫ (probe k Y).map u ≫ (probeAdjunction a Y).hom.app p =
    ((probe k X).map u ≫ (probeAdjunction a X).hom.app p) ≫ (probeMap k (R.map f)).app p
  rw [← Category.assoc,← (probeMap k f).naturality,Category.assoc,Category.assoc]
  exact congrArg ((probe k X).map u ≫ ·) (NatTrans.congr_app (probeAdjunction_natural (k := k) a f) p)

/-- The comparison intertwines the two restrictions naturally on the
whole opposite category. -/
def comparison :
    dualYoneda k N ⋙ vectorRestriction T ≅
      R.op ⋙ dualYoneda k P ⋙ vectorRestriction S :=
  NatIso.ofComponents (fun X =>
    ObjectProperty.isoMk _ (ObjectProperty.isoMk _ (comparisonAt S T a e X.unop))) (by
    intro X Y f
    exact ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (comparisonAt_natural S T a e f.unop)))
end CatLib.vectorRestriction
