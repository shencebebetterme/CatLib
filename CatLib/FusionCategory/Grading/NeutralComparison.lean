/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:36:10 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ProductReindex
public import CatLib.FusionCategory.Grading.RegularComparison

/-!
# Recognition of a comparison over a prescribed neutral marking

The neutral embeddings of both systems are constructed by evaluation
at the unit, followed by passage to inverse tensor functors. The
right action square at degree one identifies the resulting markings.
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

namespace Rebase
open BalancedBifunctor TensorReassociation
variable {e}
    {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k A A}
    {N : FiniteSemisimpleBimoduleCategory.{u+1,u} k B B}
    {J : BimoduleCategoryEquivalence A A M.carrier (rebase e N).carrier}
    (hm : M = regular k A) (hn : N = regular k B)
    (T : BimoduleTensorProduct.{u,u+1} k A A A M.carrier M.carrier M.carrier)
    (S : BimoduleTensorProduct.{u,u+1} k B B B N.carrier N.carrier N.carrier)
    (t : PairChange T.outer (rebaseProduct e S).outer J.functor J.functor J.functor)
    {a : T.tensor.obj.tripleLeft T.tensor.obj ≅ T.tensor.obj.tripleRight T.tensor.obj}
    {b : S.tensor.obj.tripleLeft S.tensor.obj ≅ S.tensor.obj.tripleRight S.tensor.obj}
    (ha : IsReassociation T.outer T.outer T.outer T.outer a)
    (hb : IsReassociation S.outer S.outer S.outer S.outer b)
    {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] [Preadditive C] [Preadditive D]
    [Linear k C] [Linear k D] {L : TensorReassociation C} {R : TensorReassociation D}
    {d : L.GradedStructure k G} {d' : R.GradedStructure k G}
    (z : d.Correction) (z' : d'.Correction)
    (U : M.carrier ⥤ C) [U.Linear k] [U.Full] [U.Faithful] [U.Additive]
    (V : N.carrier ⥤ D) [V.Linear k] [V.Full] [V.Faithful] [V.Additive]
    (u : ∀ X, d.grade (U.obj X) = 1) (u' : ∀ X, d.grade X = 1 → U.essImage X)
    (v : ∀ X, d'.grade (V.obj X) = 1) (v' : ∀ X, d'.grade X = 1 → V.essImage X)
    (p : (reassociation a).Comparison L U) (q : (reassociation b).Comparison R V)
    (F : C ⥤ D) (m : ∀ X Y, R.tensor (F.obj X) (F.obj Y) ≅ F.obj (L.tensor X Y))
local notation "E" => J.functor.toFunctor
local notation "Xn" => neutralOfRegular M hm T a ha U u u' p z
local notation "Yn" => neutralOfRegular N hn S b hb V v v' q z'

theorem neutral_square (reg : Regular e M N J)
    (hz : z.val 1 1 1 = 1) (hz' : z'.val 1 1 1 = 1)
    (h : ∀ X Y Z : M.carrier,
      (E).map (a.hom.app (X,Y,Z)) ≫ (t.app X (T.tensor.obj.toFunctor.obj (Y,Z))).hom ≫
          (S.tensor.obj.second ((E).obj X)).map (t.app Y Z).hom =
        (t.app (T.tensor.obj.toFunctor.obj (X,Y)) Z).hom ≫
          (S.tensor.obj.first ((E).obj Z)).map (t.app X Y).hom ≫
            b.hom.app ((E).obj X,(E).obj Y,(E).obj Z))
    (w : U ⋙ F ≅ E ⋙ V)
    (hw : ∀ X Y : M.carrier, (m (U.obj X) (U.obj Y)).hom ≫ F.map (p.μ X Y).hom ≫
        w.hom.app (T.tensor.obj.toFunctor.obj (X,Y)) ≫ V.map (t.app X Y).hom =
      R.map (w.hom.app X) (w.hom.app Y) ≫ (q.μ ((E).obj X) ((E).obj Y)).hom) :
    ∃ i : (Xn).base ⋙ F ≅ e ⋙ (Yn).base, ∀ X Y : A,
      (m ((Xn).base.obj X) ((Xn).base.obj Y)).hom ≫ F.map ((Xn).μ X Y).hom ≫
          i.hom.app (X ⊗ Y) =
        R.map (i.hom.app X) (i.hom.app Y) ≫ ((Yn).μ (e.obj X) (e.obj Y)).hom ≫
          (Yn).base.map (Functor.LaxMonoidal.μ e X Y) := by
  cases reg
  let j : RegularMap e T.outer S.outer := {
    app := t.app
    natural := t.naturality
    right := fun X Y Z => t.right Z X Y }
  let p' := T.correctedComparison z a u p
  let q' := S.correctedComparison z' b v q
  let a' := scaleNatIso (z.val 1 1 1) a
  let b' := scaleNatIso (z'.val 1 1 1) b
  have h' : j.Intertwines a' b' := by
    have ea : a' = a := by
      apply Iso.ext
      exact NatTrans.ext (funext fun i => by
        change z.val 1 1 1 • a.hom.app i = _
        rw [hz,one_smul])
    have eb : b' = b := by
      apply Iso.ext
      exact NatTrans.ext (funext fun i => by
        change z'.val 1 1 1 • b.hom.app i = _
        rw [hz',one_smul])
    rw [ea,eb]
    exact h
  let tEq : T.tensor.obj.atUnit.IsEquivalence := T.toRelativeDeligneTensorProduct.atUnit_isEquivalence
    (BimoduleTensorProduct.regular.{u,u+1} (C := A) (k := k)).tensor.property
  let sEq : S.tensor.obj.atUnit.IsEquivalence := S.toRelativeDeligneTensorProduct.atUnit_isEquivalence
    (BimoduleTensorProduct.regular.{u,u+1} (C := B) (k := k)).tensor.property
  have pa : (reassociation a').PentagonAt (𝟙_ A) := fun X Y Z =>
    p'.pentagon X Y Z (𝟙_ A) (z.property _ _ _ _)
  have pb : (reassociation b').PentagonAt (𝟙_ B) := fun X Y Z =>
    q'.pentagon X Y Z (𝟙_ B) (z'.property _ _ _ _)
  exact @RegularMap.inverse_chart A B _ _ _ _ e _ _ _ _ _ _ a' b' j tEq sEq
    (T.scale_rightCompatible a (fun X Y Z W => ha.right W X Y Z) _)
    (S.scale_rightCompatible b (fun X Y Z W => hb.right W X Y Z) _)
    pa pb C D _ _ _ _ U V p' q' F m h' w hw

end Rebase
end CatLib.PicardMultiplication
