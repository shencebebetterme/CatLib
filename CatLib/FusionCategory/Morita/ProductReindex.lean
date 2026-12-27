/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:26:29 +08:00
-/
module

public import CatLib.TensorCategory.Module.CentralProductInput
public import CatLib.TensorCategory.Module.TranslationIntertwiners
public import CatLib.FusionCategory.Morita.TranslationChange

/-! # How the center comparison changes with the products

For `v : F ⋙ G ≅ H`, a change of output multiplies `v` by the induced
isomorphism out of `H` on the right. Changes of the two inputs multiply
`v` on the left by the horizontal composite of the corresponding
isomorphisms out of `F` and `G`.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleTensorProduct.Realizes
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open FiniteSemisimpleBimoduleCategory
universe u z
variable {k : Type u} [Field k] {C D E : Type z}
    [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {M : FiniteSemisimpleBimoduleCategory.{z,u} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{z,u} k D E}
    {P : FiniteSemisimpleBimoduleCategory.{z,u} k C E}
    {T : BimoduleTensorProduct.{u,z} k C D E M.carrier N.carrier P.carrier}
    {F : Center C ⥤ Center D} {G : Center D ⥤ Center E} {H : Center C ⥤ Center E}
    [F.Monoidal] [G.Monoidal] [H.Monoidal]
    {e : CentralTranslationComparison M.carrier (F ⋙ CenterOpposite.functor D)}
    {d : CentralTranslationComparison N.carrier (G ⋙ CenterOpposite.functor E)}
    {f : CentralTranslationComparison P.carrier (H ⋙ CenterOpposite.functor E)}
    {v : F ⋙ G ≅ H}
    {M' : FiniteSemisimpleBimoduleCategory.{z,u} k C D}
    {N' : FiniteSemisimpleBimoduleCategory.{z,u} k D E}
    {P' : FiniteSemisimpleBimoduleCategory.{z,u} k C E}
    {F' : Center C ⥤ Center D} {G' : Center D ⥤ Center E} {H' : Center C ⥤ Center E}
    [F'.Monoidal] [G'.Monoidal] [H'.Monoidal]
    {e' : CentralTranslationComparison M'.carrier (F' ⋙ CenterOpposite.functor D)}
    {d' : CentralTranslationComparison N'.carrier (G' ⋙ CenterOpposite.functor E)}
    {f' : CentralTranslationComparison P'.carrier (H' ⋙ CenterOpposite.functor E)}

/-- Changing both inputs by bimodule equivalences induces the horizontal
composite `G'(α_Z) ≫ β_(F(Z))` on the transported object. -/
theorem changeSource [M.rightActionDual.IsEquivalence] [N.rightActionDual.IsEquivalence]
    (ht : T.Realizes e d f v)
    (α : F' ≅ F) (β : G' ≅ G) [α.hom.IsMonoidal] [β.hom.IsMonoidal]
    (J : BimoduleCategoryEquivalence C D M'.carrier M.carrier)
    (L : BimoduleCategoryEquivalence D E N'.carrier N.carrier)
    [J.functor.toFunctor.Linear k] [L.functor.toFunctor.Linear k]
    (hJ : e'.PreservedBy (reindexTranslation e α) J.functor)
    (hL : d'.PreservedBy (reindexTranslation d β) L.functor) :
    (T.ofSourceEquivalence J L).Realizes e' d' f
      ((Functor.isoWhiskerRight α G' ≪≫ Functor.isoWhiskerLeft F β) ≪≫ v) := by
  have he : (reindexTranslation e α).Intertwines e α.hom := reindexTranslation_app e α
  have hd : (reindexTranslation d β).Intertwines d β.hom := reindexTranslation_app d β
  intro Z m n
  let i := (J.functor.toFunctor.obj m, L.functor.toFunctor.obj n)
  change ((T.outer.precompose J.functor L.functor).centralIso e' d' Z m n).hom ≫
      T.tensor.obj.toFunctor.obj i ⊴ᵣ
        ((G'.map (α.hom.app Z) ≫ β.hom.app (F.obj Z)) ≫ v.hom.app Z).f = _
  erw [T.outer.centralIso_precompose J.functor L.functor hJ hL,
    Center.comp_f, actionHomRight_comp, ← Category.assoc, T.outer.centralIso_intertwines he hd]
  exact ht Z i.1 i.2

/-- Changing the product target by a bimodule equivalence postcomposes the
comparison by the corresponding isomorphism out of `H`. -/
theorem changeTarget [P'.rightActionDual.IsEquivalence] (ht : T.Realizes e d f v)
    (γ : H ≅ H') [γ.hom.IsMonoidal]
    (K : BimoduleCategoryEquivalence C E P.carrier P'.carrier)
    [K.functor.toFunctor.Linear k]
    (hK : f.PreservedBy (reindexTranslation f' γ) K.functor) :
    (T.ofTargetEquivalence K).Realizes e d f' (v ≪≫ γ) := by
  intro Z m n
  change ((T.outer.postcompose K.functor).centralIso e d Z m n).hom ≫
      K.functor.toFunctor.obj (T.tensor.obj.toFunctor.obj (m,n)) ⊴ᵣ
        (v.hom.app Z ≫ γ.hom.app Z).f = _
  rw [Center.comp_f, actionHomRight_comp, ← Category.assoc,
    T.outer.centralIso_postcompose_map hK Z m n _ (ht Z m n)]
  exact reindexTranslation_app f' γ Z _

end CatLib.BimoduleTensorProduct.Realizes
