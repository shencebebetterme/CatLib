/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:53:12 +08:00
-/
module

public import CatLib.FusionCategory.Morita.EnvelopingTranslation
public import CatLib.TensorCategory.Presentable.Central
public import CatLib.FusionCategory.Morita.EnvelopingCenter

/-! # Exterior comparison for the two central actions

Compare the central functors on each unit section, then use their
braidings to recover the monoidal comparison on the product.
-/

@[expose] public section
noncomputable section
namespace CatLib.EnvelopingAction
open CategoryTheory Category MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LeftLinear Functor.LaxMonoidal Functor.OplaxMonoidal
open RelativeHalfBraiding TensorCategory DualModuleCategory
open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction
attribute [local instance] endofunctorMonoidalCategory monoidalOppositeLeftAction
  MultifusionCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2250000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe v u
variable {k : Type*} [Field k] {C D : Type*} {E : Type u}
    [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [MultifusionCategory k C] [MultifusionCategory k D] [MultifusionCategory k E]
    (T : DeligneTensorProduct.{v,u} k C Dᴹᵒᵖ E) [T.tensor.obj.Monoidal]

variable (M : FiniteSemisimpleBimoduleCategory.{u,v} k C D)
    [MonoidalLeftAction E M.carrier] [LinearModuleCategory E M.carrier k]
    (q : PairInterchange.Presentation (BimoduleCategory.pairInterchange C D M.carrier)
      (T.tensor.obj ⋙ curriedActionMop E M.carrier))
local notation "P" => M.carrier
local notation "J" => T.tensor.obj
local notation "K" => T.dualToBimodule q
local notation "ctr" => T.centerExterior ⋙ centerAction E (P) k
local notation "B" => (BimoduleFunctor C D (P) (P))ᴹᵒᵖ
local notation "A" => J ⋙ curriedActionMop E (P)
local notation "I₁" => (𝟙_ (Center C))
local notation "I₂" => (𝟙_ (Center Dᴹᵒᵖ))
local notation "L" => Prod.sectL (Center C) I₂
local notation "R" => Prod.sectR I₁ (Center Dᴹᵒᵖ)
attribute [local instance] FiniteSemisimpleBimoduleCategory.linearModule
  FiniteSemisimpleBimoduleCategory.rightAdd actionLeft_preservesFiniteColimits

open FiniteSemisimpleBimoduleCategory

theorem exterior_tensor (Z W : Center C × Center Dᴹᵒᵖ) (m : P) :
    (μ (ctr) Z W).f.unmop.hom.hom.app m =
      (μ (A) (Z.1.1, Z.2.1) (W.1.1, W.2.1)).unmop.app m := by
  change (αₗ (T.centerExterior.obj Z).1 (T.centerExterior.obj W).1 m).inv ≫
    (μ T.centerExterior Z W).f ⊵ₗ m = _
  rw [T.centerExterior_tensorator]
  rfl

theorem left_tensor (Z W : Center C) (m : P) :
    (μ (L ⋙ (ctr)) Z W).f.unmop.hom.hom.app m =
      (μ (Prod.sectL C (𝟙_ Dᴹᵒᵖ) ⋙ (A)) Z.1 W.1).unmop.app m := by
  change (μ (ctr) ((L).obj Z) ((L).obj W)).f.unmop.hom.hom.app m ≫
    ((ctr).map (μ (L) Z W)).f.unmop.hom.hom.app m = _
  rw [exterior_tensor]
  rfl

theorem right_tensor (Z W : Center Dᴹᵒᵖ) (m : P) :
    (μ (R ⋙ (ctr)) Z W).f.unmop.hom.hom.app m =
      (μ (Prod.sectR (𝟙_ C) Dᴹᵒᵖ ⋙ (A)) Z.1 W.1).unmop.app m := by
  change (μ (ctr) ((R).obj Z) ((R).obj W)).f.unmop.hom.hom.app m ≫
    ((ctr).map (μ (R) Z W)).f.unmop.hom.hom.app m = _
  rw [exterior_tensor]
  rfl

section Translations
variable [(T.dualToBimodule q).IsEquivalence]

theorem right_compare :
    MonoidallyIsomorphic M.centerRightMop ((R ⋙ (ctr)) ⋙ FusionCenter.mapEquivalence (K)) := by
  apply FusionCenter.compareOver (K) (R ⋙ (ctr)) M.centerRightMop (rightUnderlying T M q)
  · intro Z W
    rw [centerRightMop_tensor]
    apply Quiver.Hom.unmop_inj
    apply BimoduleFunctor.Hom.ext
    ext m
    let i := rightUnderlying T M q
    change (μ M.rightCentralEndofunctor Z W).unmop.hom.app m ≫
      (i.hom.app (Z ⊗ W)).unmop.hom.app m =
      (i.hom.app Z ⊗ₘ i.hom.app W).unmop.hom.app m ≫
      (μ (K) ((R ⋙ (ctr)).obj Z).1 ((R ⋙ (ctr)).obj W).1).unmop.hom.app m ≫
      (μ (R ⋙ (ctr)) Z W).f.unmop.hom.hom.app m
    erw [rightCentralEndofunctor_tensor, tensor, id_comp, right_tensor]
    have h := NatTrans.IsMonoidal.tensor (τ := q.rightIso.hom) Z.1 W.1
    rw [MonoidalCategory.tensorHom_def] at h ⊢
    exact congrArg (fun g => g.unmop.app m) h
  intro Z S
  apply Quiver.Hom.unmop_inj
  apply BimoduleFunctor.Hom.ext
  ext m
  let V := ((R ⋙ (ctr)).obj Z).1
  change (q.rightIso.hom.app Z.1).unmop.app (S.unmop.obj.toFunctor.obj m) ≫
      (μ (K) V S).unmop.hom.app m ≫ μₗ S.unmop.obj.toFunctor ((J).obj (𝟙_ C,Z.1)) m =
    ((M.centerRightMop.obj Z).2.β ((K).obj S)).hom.unmop.hom.app m ≫
      S.unmop.obj.toFunctor.map ((q.rightIso.hom.app Z.1).unmop.app m) ≫
      (μ (K) S V).unmop.hom.app m
  erw [centerRightMop_crossing, tensor, tensor, id_comp, comp_id]
  exact right_lineator T q S Z.1 m



theorem left_compare :
    MonoidallyIsomorphic M.centerLeft ((L ⋙ (ctr)) ⋙ FusionCenter.mapEquivalence (K)) := by
  apply FusionCenter.compareOver (K) (L ⋙ (ctr)) M.centerLeft (leftUnderlying T M q)
  · intro Z W
    rw [centerLeft_tensor]
    apply Quiver.Hom.unmop_inj
    apply BimoduleFunctor.Hom.ext
    ext m
    let i := leftUnderlying T M q
    change (μ M.centralEndofunctor Z W).unmop.hom.app m ≫
      (i.hom.app (Z ⊗ W)).unmop.hom.app m =
      (i.hom.app Z ⊗ₘ i.hom.app W).unmop.hom.app m ≫
      (μ (K) ((L ⋙ (ctr)).obj Z).1 ((L ⋙ (ctr)).obj W).1).unmop.hom.app m ≫
      (μ (L ⋙ (ctr)) Z W).f.unmop.hom.hom.app m
    erw [centralEndofunctor_tensor, tensor, id_comp, left_tensor]
    have h := NatTrans.IsMonoidal.tensor (τ := q.leftIso.hom) Z.1 W.1
    rw [MonoidalCategory.tensorHom_def] at h ⊢
    exact congrArg (fun g => g.unmop.app m) h
  intro Z S
  apply Quiver.Hom.unmop_inj
  apply BimoduleFunctor.Hom.ext
  ext m
  let V := ((L ⋙ (ctr)).obj Z).1
  change (q.leftIso.hom.app Z.1).unmop.app (S.unmop.obj.toFunctor.obj m) ≫
      (μ (K) V S).unmop.hom.app m ≫ μₗ S.unmop.obj.toFunctor ((J).obj (Z.1,𝟙_ Dᴹᵒᵖ)) m =
    ((M.centerLeft.obj Z).2.β ((K).obj S)).hom.unmop.hom.app m ≫
      S.unmop.obj.toFunctor.map ((q.leftIso.hom.app Z.1).unmop.app m) ≫
      (μ (K) S V).unmop.hom.app m
  erw [centerLeft_crossing, tensor, tensor, id_comp, comp_id]
  exact left_lineator T q S Z.1 m

attribute [local instance] productBraiding

theorem sections :
    MonoidallyIsomorphic ((L ⋙ (ctr)).prod (R ⋙ (ctr)) ⋙ MonoidalCategory.tensor _) (ctr) := by
  let a := PositiveAction.reverseBoth T.centerExterior
  let b := PositiveAction.centerActionReverseSource k E (P)
  let := reverseBraiding (Center C)
  let := reverseBraiding (Center Dᴹᵒᵖ)
  let := reverseBraiding (Center E)
  let : T.centerExterior.Braided := a
  let : (centerAction E (P) k).Braided := b
  exact ⟨prodSectIso (ctr), prodSectIso_isMonoidal (F := (ctr)) (fun _ _ _ _ =>
    Functor.LaxBraided.braided (F := (ctr)) _ _)⟩

end Translations

open MonoidallyIsomorphic in
/-- The central functor of a bimodule is obtained by central translation
for the enveloping category and transport to bimodule endofunctors. -/
theorem compare :
    letI := T.dualToBimodule_isEquivalence q M.endofunctor_rightExact
    MonoidallyIsomorphic M.centerPair (T.envelopingCenter ⋙ centerAction E (P) k ⋙
      FusionCenter.mapEquivalence (K)) := by
  let := T.dualToBimodule_isEquivalence q M.endofunctor_rightExact
  let H := FusionCenter.mapEquivalence (K)
  let U := (𝟭 (Center C)).prod (CenterOpposite.functor D)
  let S := M.centerLeft.prod M.centerRightMop
  have e : MonoidallyIsomorphic M.centerLeft (𝟭 _ ⋙ M.centerLeft) :=
    MonoidallyIsomorphic.symm ⟨Functor.leftUnitor _,inferInstanceAs (Functor.leftUnitor _).hom.IsMonoidal⟩
  have b := comparePairs H (left_compare T M q) (right_compare T M q)
  have c := b.trans ((sections T M).whiskerRight H)
  exact ((prod _ _ e (MonoidallyIsomorphic.refl M.centerRight)).whiskerRight
      (MonoidalCategory.tensor (Center (B)))).trans <|
    (MonoidallyIsomorphic.assoc U S _).trans <|
    (c.whiskerLeft U).trans <|
    ((MonoidallyIsomorphic.assoc T.centerExterior _ H).whiskerLeft U).trans
      (MonoidallyIsomorphic.assoc U _ _).symm

end CatLib.EnvelopingAction
