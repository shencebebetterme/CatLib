/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:02:26 +08:00
-/
module

public import CatLib.TensorCategory.Module.PairChangeIsomorphism

/-! # Pasting balanced changes of variables

A change of pairing records an actual balanced natural isomorphism. Its
inverse along three equivalences uses the adjoint unit at the output, so
pasting the two changes is compatible with all three counits.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace BimoduleCategoryEquivalence
open BimoduleFunctor
variable {C D M N : Type*} [Category* C] [Category* D] [Category* M] [Category* N]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  [MonoidalRightAction D M] [MonoidalRightAction D N] [BimoduleCategory C D M] [BimoduleCategory C D N]
  (e : BimoduleCategoryEquivalence C D M N)

/-- Correct the bimodule unit so that it satisfies the triangle identity
with the given counit, as in the underlying equivalence. -/
def adjointUnit : BimoduleFunctor.id C D M ≅ e.functor.comp e.inverse :=
  let F := e.functor
  let G := e.inverse
  (((((e.unitIso ≪≫ (precompose F).mapIso (BimoduleFunctor.leftUnitor G).symm) ≪≫
    (precompose F).mapIso ((postcompose G).mapIso e.counitIso.symm)) ≪≫
    (precompose F).mapIso (BimoduleFunctor.associator G F G)) ≪≫
    (BimoduleFunctor.associator F G (F.comp G)).symm) ≪≫
    (postcompose (F.comp G)).mapIso e.unitIso.symm) ≪≫
    BimoduleFunctor.leftUnitor (F.comp G)

theorem map_adjointUnit_inv (X : M) :
    e.functor.toFunctor.map (e.adjointUnit.inv.hom.app X) =
    e.counitIso.hom.hom.app (e.functor.toFunctor.obj X) := by
  exact (e.toEquivalence.counit_app_functor X).symm

end BimoduleCategoryEquivalence

namespace BalancedBifunctor.PairChange
open OuterActions
variable {C D E M N P M' N' Q : Type*}
    [Category* C] [Category* D] [Category* E] [Category* M] [Category* N] [Category* P]
    [Category* M'] [Category* N'] [Category* Q]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction E N]
    [MonoidalLeftAction C P] [MonoidalRightAction E P]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E P]
    [MonoidalLeftAction C M'] [MonoidalRightAction D M']
    [MonoidalLeftAction D N'] [MonoidalRightAction E N']
    [MonoidalLeftAction C Q] [MonoidalRightAction E Q]
    [BimoduleCategory C D M'] [BimoduleCategory D E N'] [BimoduleCategory C E Q]
    {T : BalancedBifunctor D M N P} {U : BalancedBifunctor D M' N' Q}
    {t : T.OuterActions C E} {u : U.OuterActions C E}
    {J : BimoduleCategoryEquivalence C D M M'}
    {L : BimoduleCategoryEquivalence D E N N'}
    {K : BimoduleCategoryEquivalence C E P Q}
    (a : PairChange t u J.functor L.functor K.functor)

/-- Invert a square by inserting the two counits and cancelling the
output comparison using the adjoint unit. -/
def symm : PairChange u t J.symm.functor L.symm.functor K.symm.functor := by
  let s := ((u.precomposeCompIso J.functor L.functor J.inverse L.inverse).trans
    (u.precomposeIso J.counitIso L.counitIso)).trans u.precomposeId
  let v : ((t.postcompose K.functor).postcompose K.inverse).LinearIso t :=
    ⟨_, (isLinearIso_postcompose_comp t K.functor K.inverse).trans
      (isLinearIso_of_trivialization t K.adjointUnit).symm⟩
  let h : (t.postcompose K.functor).LinearIso (u.precompose J.functor L.functor) := ⟨a.i,a.linear⟩
  let w := (((s.symm.trans (h.precompose J.inverse L.inverse).symm).postcompose K.inverse).trans
    ((t.postcompose K.functor).interchangeIso J.inverse L.inverse K.inverse)).trans
    (v.precompose J.inverse L.inverse)
  exact ⟨w.val,w.property⟩

variable {M'' N'' R : Type*} [Category* M''] [Category* N''] [Category* R]
    [MonoidalLeftAction C M''] [MonoidalRightAction D M'']
    [MonoidalLeftAction D N''] [MonoidalRightAction E N'']
    [MonoidalLeftAction C R] [MonoidalRightAction E R]
    [BimoduleCategory C D M''] [BimoduleCategory D E N''] [BimoduleCategory C E R]
    {V : BalancedBifunctor D M'' N'' R} {v : V.OuterActions C E}
    {J' : BimoduleCategoryEquivalence C D M' M''}
    {L' : BimoduleCategoryEquivalence D E N' N''}
    {K' : BimoduleCategoryEquivalence C E Q R}
    (b : PairChange u v J'.functor L'.functor K'.functor)

/-- Paste two actual squares of balanced pairings. -/
def trans : PairChange t v (J.trans J').functor (L.trans L').functor (K.trans K').functor := by
  let p : ((t.postcompose K.functor).postcompose K'.functor).LinearIso
      (t.postcompose (K.functor.comp K'.functor)) :=
    ⟨_, isLinearIso_postcompose_comp t K.functor K'.functor⟩
  let h : (t.postcompose K.functor).LinearIso (u.precompose J.functor L.functor) := ⟨a.i,a.linear⟩
  let h' : (u.postcompose K'.functor).LinearIso (v.precompose J'.functor L'.functor) := ⟨b.i,b.linear⟩
  let w := (((p.symm.trans (h.postcompose K'.functor)).trans
    (u.interchangeIso J.functor L.functor K'.functor)).trans
    (h'.precompose J.functor L.functor)).trans
    (v.precomposeCompIso J'.functor L'.functor J.functor L.functor)
  exact ⟨w.val,w.property⟩

theorem trans_app (m : M) (n : N) :
    ((a.trans b).app m n).hom = K'.functor.toFunctor.map (a.app m n).hom ≫
      (b.app (J.functor.toFunctor.obj m) (L.functor.toFunctor.obj n)).hom := by
  change (((𝟙 _ ≫ _) ≫ 𝟙 _) ≫ _) ≫ 𝟙 _ = _
  simp only [Category.id_comp,Category.comp_id]
  rfl

theorem symm_app (m : M') (n : N') :
    (a.symm.app m n).hom =
      K.inverse.toFunctor.map (U.toFunctor.map (J.counitIso.inv.hom.app m ×ₘ L.counitIso.inv.hom.app n) ≫
        (a.app (J.inverse.toFunctor.obj m) (L.inverse.toFunctor.obj n)).inv) ≫
        K.adjointUnit.inv.hom.app (T.toFunctor.obj (J.inverse.toFunctor.obj m, L.inverse.toFunctor.obj n)) := by
  change (K.inverse.toFunctor.map ((𝟙 _ ≫ _ ≫ 𝟙 _) ≫ _) ≫ 𝟙 _) ≫ (𝟙 _ ≫ _) = _
  simp only [Category.id_comp, Category.comp_id]
  rfl

@[reassoc] theorem symm_trans_app (m : M') (n : N') :
    ((a.symm.trans a).app m n).hom ≫
      U.toFunctor.map (J.counitIso.hom.hom.app m ×ₘ L.counitIso.hom.hom.app n) =
      K.counitIso.hom.hom.app (U.toFunctor.obj (m,n)) := by
  rw [trans_app, symm_app, K.functor.toFunctor.map_comp, K.map_adjointUnit_inv, Category.assoc]
  erw [K.toEquivalence.counit_naturality, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  let c := (J.toEquivalence.counitIso.app m).prod (L.toEquivalence.counitIso.app n)
  erw [(U.toFunctor.mapIso c).inv_hom_id, Category.comp_id]
  rfl

end BalancedBifunctor.PairChange
end CatLib
