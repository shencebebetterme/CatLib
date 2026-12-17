/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:34:09 +08:00
-/
module

public import CatLib.FusionCategory.Morita.TranslationEquivalence
public import CatLib.FusionCategory.Morita.CenterMultiplication
public import CatLib.TensorCategory.Module.CentralProductTarget

/-!
# Realizing a prescribed multiplication isomorphism on centers

Fix central translations on `M`, `N`, and `P`, and a relative tensor product
`M ⊠_D N ≃ P`. A monoidal comparison `G(F(Z)) ≅ H(Z)` can always be realized
by changing that product by a bimodule autoequivalence of `P`. In particular,
the comparison on every pure tensor is exactly the prescribed one.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*, §§5, 8.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
attribute [local instance] FiniteSemisimpleBimoduleCategory.linearModule

section
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] {P : FiniteSemisimpleBimoduleCategory k C D}
    [P.rightActionDual.IsEquivalence] {F G : Center C ⥤ Center D} [F.Monoidal] [G.Monoidal]
    (f : CentralTranslationComparison P.carrier (G ⋙ CenterOpposite.functor D))
    (v : F ≅ G) [v.hom.IsMonoidal]

/-- Reindex a comparison along `v : F ≅ G`, keeping both actions and the tensor
structure. Its new components land in `p · F(Z)`. -/
def FiniteSemisimpleBimoduleCategory.reindexTranslation :
    CentralTranslationComparison P.carrier (F ⋙ CenterOpposite.functor D) := by
  let (X : C) : PreservesFiniteColimits (actionLeft P.carrier X) := (P.leftBy X).1
  let i := Functor.isoWhiskerRight v.symm (CenterOpposite.functor D)
  let : i.hom.IsMonoidal := inferInstanceAs
    (Functor.whiskerRight v.inv (CenterOpposite.functor D)).IsMonoidal
  exact changeTransport f i

/-- After reindexing, applying `v` recovers the original comparison objectwise. -/
theorem FiniteSemisimpleBimoduleCategory.reindexTranslation_app (Z : Center C) (p : P.carrier) :
    ((reindexTranslation f v).iso Z p).hom ≫ p ⊴ᵣ (v.hom.app Z).f = (f.iso Z p).hom := by
  change ((f.iso Z p).hom ≫ p ⊴ᵣ (v.inv.app Z).f) ≫ _ = _
  have w := congrArg Center.Hom.f (v.inv_hom_id_app Z)
  change (v.inv.app Z).f ≫ (v.hom.app Z).f = 𝟙 _ at w
  erw [Category.assoc, ← MonoidalRightAction.actionHomRight_comp, w,
    MonoidalRightAction.actionHomRight_id, Category.comp_id]

end

namespace BimoduleTensorProduct
universe u
variable {k : Type u} [Field k] {C D E : Type (u+1)}
    [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E}
    {P : FiniteSemisimpleBimoduleCategory.{u+1,u} k C E}
    (T : BimoduleTensorProduct.{u,u+1} k C D E M.carrier N.carrier P.carrier)
    {F : Center C ⥤ Center D} {G : Center D ⥤ Center E} {H : Center C ⥤ Center E}
    [F.Monoidal] [G.Monoidal] [H.Monoidal]
    (e : CentralTranslationComparison M.carrier (F ⋙ CenterOpposite.functor D))
    (d : CentralTranslationComparison N.carrier (G ⋙ CenterOpposite.functor E))
    (f : CentralTranslationComparison P.carrier (H ⋙ CenterOpposite.functor E))
    (v : F ⋙ G ≅ H)

/-- The crossing through `m ⊠ n` agrees with the two crossings through `m`
and `n`, followed by the prescribed map `G(F(Z)) ⟶ H(Z)`. -/
def Realizes : Prop :=
  ∀ Z m n, (T.outer.centralIso e d Z m n).hom ≫
    T.tensor.obj.toFunctor.obj (m,n) ⊴ᵣ (v.hom.app Z).f =
      (f.iso Z (T.tensor.obj.toFunctor.obj (m,n))).hom

variable [IsAlgClosed k] [CharZero k] (p : P.HasInverse) [v.hom.IsMonoidal]
include p T

/-- A bimodule autoequivalence of the output corrects the product to realize
a given monoidal isomorphism on the centers. -/
theorem exists_realizing_equivalence :
    ∃ J : BimoduleCategoryEquivalence C E P.carrier P.carrier,
      letI := P.functor_linear P J.functor
      (T.ofTargetEquivalence J).Realizes e d f v := by
  let (X : C) : PreservesFiniteColimits (actionLeft P.carrier X) := (P.leftBy X).1
  let (X : C) : (actionLeft P.carrier X).Linear k := (P.leftBy X).2
  let (Y : E) : PreservesFiniteColimits (MonoidalRightAction.actionRight P.carrier Y) := (P.rightBy Y).1
  let (Y : E) : (MonoidalRightAction.actionRight P.carrier Y).Linear k := (P.rightBy Y).2
  let := p.rightActionDual_isEquivalence
  obtain ⟨a, ha⟩ := T.exists_central_comparison_on_pure e d
  let c := FiniteSemisimpleBimoduleCategory.reindexTranslation f v
  obtain ⟨J, hJ⟩ := p.exists_translation_equivalence a c
  let := P.functor_linear P J.functor
  refine ⟨J, fun Z m n => ?_⟩
  have s := T.outer.postcompose_comparison J.functor e d Z m n (ha Z m n) hJ
  change ((T.outer.postcompose J.functor).centralIso e d Z m n).hom ≫ _ = _
  rw [← s]
  exact FiniteSemisimpleBimoduleCategory.reindexTranslation_app f v Z _

/-- Realization of an arbitrary monoidal comparison by a relative tensor
product on the same three bimodule categories. -/
theorem exists_realizing_product :
    ∃ U : BimoduleTensorProduct.{u,u+1} k C D E M.carrier N.carrier P.carrier,
      U.Realizes e d f v := by
  obtain ⟨J,hJ⟩ := T.exists_realizing_equivalence e d f v p
  let := P.functor_linear P J.functor
  exact ⟨T.ofTargetEquivalence J,hJ⟩

end BimoduleTensorProduct
end CatLib
