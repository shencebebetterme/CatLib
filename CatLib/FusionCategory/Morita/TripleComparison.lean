/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:59:14 +08:00
-/
module

public import CatLib.FusionCategory.Morita.TripleRealization
public import CatLib.FusionCategory.Morita.ProductReindex
public import CatLib.TensorCategory.Module.TripleBimoduleEquivalence

/-! # Detecting balanced reassociations on the center

For four relative products with invertible final target, central transport
detects whether a specified target equivalence realizes reassociation.
The test is a single equality at each object of the source center.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleTensorProduct
open CategoryTheory MonoidalCategory FiniteSemisimpleBimoduleCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
universe u z
variable {k : Type u} [Field k] {C D E K : Type z}
    [Category.{u} C] [Category.{u} D] [Category.{u} E] [Category.{u} K]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E] [FusionCategory k K]
    {M : FiniteSemisimpleBimoduleCategory.{z,u} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{z,u} k D E}
    {P : FiniteSemisimpleBimoduleCategory.{z,u} k E K}
    {L : FiniteSemisimpleBimoduleCategory.{z,u} k C E}
    {R : FiniteSemisimpleBimoduleCategory.{z,u} k D K}
    {X : FiniteSemisimpleBimoduleCategory.{z,u} k C K}
    {U : BimoduleTensorProduct.{u,z} k C D E M.carrier N.carrier L.carrier}
    {V : BimoduleTensorProduct.{u,z} k C E K L.carrier P.carrier X.carrier}
    {W : BimoduleTensorProduct.{u,z} k D E K N.carrier P.carrier R.carrier}
    {S : BimoduleTensorProduct.{u,z} k C D K M.carrier R.carrier X.carrier}
    {F : Center C ⥤ Center D} {G : Center D ⥤ Center E} {H : Center E ⥤ Center K}
    [F.Monoidal] [G.Monoidal] [H.Monoidal]
    {a : CentralTranslationComparison M.carrier (F ⋙ CenterOpposite.functor D)}
    {b : CentralTranslationComparison N.carrier (G ⋙ CenterOpposite.functor E)}
    {c : CentralTranslationComparison P.carrier (H ⋙ CenterOpposite.functor K)}
    {A : Center C ⥤ Center E} {B : Center D ⥤ Center K} {I : Center C ⥤ Center K}
    [A.Monoidal] [B.Monoidal] [I.Monoidal]
    {l : CentralTranslationComparison L.carrier (A ⋙ CenterOpposite.functor E)}
    {r : CentralTranslationComparison R.carrier (B ⋙ CenterOpposite.functor K)}
    {x : CentralTranslationComparison X.carrier (I ⋙ CenterOpposite.functor K)}
    {i : F ⋙ G ≅ A} {j : A ⋙ H ≅ I} {o : G ⋙ H ≅ B} {s : F ⋙ B ≅ I}
    [IsAlgClosed k]

variable (U V W S) in
/-- Over an algebraically closed field, two ways of forming the triple
product admit a comparison up to a bimodule equivalence of the target. -/
theorem exists_triple_comparison :
    ∃ (J : BimoduleCategoryEquivalence C K X.carrier X.carrier)
      (α : U.tensor.obj.tripleLeft V.tensor.obj ⋙ J.functor.toFunctor ≅
        W.tensor.obj.tripleRight S.tensor.obj),
      BalancedBifunctor.IsReassociation U.outer (V.outer.postcompose J.functor) W.outer S.outer α := by
  let (p : P.carrier) : Projective p := projective_of_semisimple P.semisimple p
  exact U.exists_triple_equivalence V W S M.rightBy L.rightBy R.leftBy X.leftBy X.rightBy
    X.semisimple (split_of_isAlgClosed _ k)

variable [CharZero k]

/-- Reassociation with fixed target is equivalent to the agreement of
the two composites on central objects. -/
theorem Realizes.reassociation_iff (u : U.Realizes a b l i) (v : V.Realizes l c x j)
    (w : W.Realizes b c r o) (t : S.Realizes a r x s) (p : X.HasInverse) :
    (∃ e : U.tensor.obj.tripleLeft V.tensor.obj ≅ W.tensor.obj.tripleRight S.tensor.obj,
      BalancedBifunctor.IsReassociation U.outer V.outer W.outer S.outer e) ↔
      ∀ Z, H.map (i.hom.app Z) ≫ j.hom.app Z = o.hom.app (F.obj Z) ≫ s.hom.app Z := by
  let := p.rightActionDual_isEquivalence
  have q := CentralTranslationComparison.preservedBy_id_iff p
    (u.leftTriple v) (w.rightTriple t)
  constructor
  · rintro ⟨e, he⟩ Z
    have eq := q.mp (U.preservedBy_reassociation V W S a b c (.refl C K _) e he.postcompose_id)
    have z := NatTrans.congr_app (congrArg Iso.hom eq) Z
    change 𝟙 _ ≫ H.map (i.hom.app Z) ≫ j.hom.app Z = _ at z
    rw [Category.id_comp] at z
    exact z
  · intro h
    obtain ⟨J, α, he⟩ := U.exists_triple_comparison V W S
    apply exists_reassociation_of_preservedBy p J α he (a := a) (b := b) (c := c)
    apply q.mpr
    apply Iso.ext
    apply NatTrans.ext
    funext Z
    change 𝟙 _ ≫ H.map (i.hom.app Z) ≫ j.hom.app Z = _
    rw [Category.id_comp, h]
    rfl

variable {Y : FiniteSemisimpleBimoduleCategory.{z,u} k C K}
    {S' : BimoduleTensorProduct.{u,z} k C D K M.carrier R.carrier Y.carrier}
    {I' : Center C ⥤ Center K} [I'.Monoidal]
    {y : CentralTranslationComparison Y.carrier (I' ⋙ CenterOpposite.functor K)}
    {s' : F ⋙ B ≅ I'}

/-- The prescribed equivalence from the left target to the right target
carries a balanced reassociation precisely when its central comparison
completes the associativity diagram. -/
theorem Realizes.reassociationAlong_iff [Y.rightActionDual.IsEquivalence]
    (u : U.Realizes a b l i) (v : V.Realizes l c x j)
    (w : W.Realizes b c r o) (t : S'.Realizes a r y s') (p : Y.HasInverse)
    (γ : I ≅ I') [γ.hom.IsMonoidal]
    (J : BimoduleCategoryEquivalence C K X.carrier Y.carrier)
    (hJ : x.PreservedBy (reindexTranslation y γ) J.functor) :
    (∃ α : U.tensor.obj.tripleLeft V.tensor.obj ⋙ J.functor.toFunctor ≅
          W.tensor.obj.tripleRight S'.tensor.obj,
      BalancedBifunctor.IsReassociation U.outer (V.outer.postcompose J.functor) W.outer S'.outer α) ↔
      ∀ Z, H.map (i.hom.app Z) ≫ j.hom.app Z ≫ γ.hom.app Z =
        o.hom.app (F.obj Z) ≫ s'.hom.app Z := by
  let := X.functor_linear Y J.functor
  exact u.reassociation_iff (v.changeTarget γ J hJ) w t p

end CatLib.BimoduleTensorProduct
