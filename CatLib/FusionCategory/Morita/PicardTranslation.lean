/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:28:48 +08:00
-/
module

public import CatLib.TensorCategory.Center.PicardProduct
public import CatLib.TensorCategory.Module.BimoduleProductMap
public import CatLib.FusionCategory.Morita.ProductChange
public import CatLib.FusionCategory.Morita.ProductClasses

/-! # Central translation of positive Picard modules

Over a fusion category every exact module is semisimple. The right action
provided by positive induction turns a Picard module into a finite semisimple
bimodule with the same translations. This lets us compare relative products,
including their changes under bimodule equivalences, on the center.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open FiniteSemisimpleBimoduleCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u z

section
variable {k : Type u} [Field k] {C : Type z} [Category.{u} C]
    [FusionCategory k C] [BraidedCategory C] (M : PicardModule k C)

/-- Exactness implies semisimplicity by acting with the projective unit. -/
theorem semisimple (m : M.carrier) : IsFiniteSemisimple m := by
  have : Projective (𝟙_ C) := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
  apply semisimple_of_split_sequences _ (LocallyFinite.finite_length (k := k) m)
  intro S hS _
  have := (isExactModuleAction_iff_of_projective_unit C).mp M.exactAction S.X₃
  exact ⟨hS.splittingOfProjective⟩

/-- The positive bimodule, with both actions given on objects by left translation. -/
def fusionBimodule : FiniteSemisimpleBimoduleCategory.{max z u,u} k C C where
  carrier := M.morita.carrier
  semisimple := M.semisimple
  leftAt m := ⟨M.linearAction.rightExact_right m,M.linearAction.linear_right m⟩
  leftBy X := ⟨(actionLeft_exact X).2,inferInstance⟩
  rightAt m := ⟨M.linearAction.rightExact_right m,M.linearAction.linear_right m⟩
  rightBy X := (M.morita.dual.equiv.functor.obj (MonoidalOpposite.mop X)).unmop.property

/-- Left-to-right transport on the center before inversion and restriction. -/
abbrev centralTransport := M.morita.transport.equiv.functor

/-- The coherent crossings inducing this transport on the center. -/
def translation :
    CentralTranslationComparison M.fusionBimodule.carrier
      (M.centralTransport ⋙ CenterOpposite.functor C) :=
  M.morita.dual.selected_translation.some

variable [IsAlgClosed k] (N : PicardModule k C)
local notation "ProdPic" => M.product N

/-- A lift to the chosen relative product, retaining both outer linearities
and the middle balancing. -/
abbrev IsProductChange
    (J : BimoduleCategoryEquivalence C C M.fusionBimodule.carrier M.fusionBimodule.carrier)
    (L : BimoduleCategoryEquivalence C C N.fusionBimodule.carrier N.fusionBimodule.carrier)
    (K : BimoduleCategoryEquivalence C C
      (ProdPic).fusionBimodule.carrier (ProdPic).fusionBimodule.carrier) : Prop :=
  (M.productTensor N).IsProductMap (M.productTensor N) J L K

end

variable {k : Type u} [Field k] {C : Type (max z u)} [Category.{u} C]
    [FusionCategory k C] [BraidedCategory C] (M : PicardModule k C)
    [IsAlgClosed k]

/-- The same two-sided inverse works for the positive bimodule. -/
theorem hasInverse : M.fusionBimodule.HasInverse := by
  obtain ⟨N,h⟩ := PicardClasses.exists_inverse.{max z u,u} M
  exact ⟨N.fusionBimodule,h⟩

variable [CharZero k]

instance transportRightActionDual : M.fusionBimodule.rightActionDual.IsEquivalence :=
  (hasInverse.{u,z} M).rightActionDual_isEquivalence

/-- A change of bimodule representative acts by a monoidal automorphism of
its central transport. -/
def centralChange (J : BimoduleCategoryEquivalence C C
    M.fusionBimodule.carrier M.fusionBimodule.carrier) :
    M.centralTransport ≅ M.centralTransport :=
  (M.translation.exists_changeIso J).choose

instance centralChange_monoidal (J : BimoduleCategoryEquivalence C C
    M.fusionBimodule.carrier M.fusionBimodule.carrier) :
    (centralChange.{u,z} M J).hom.IsMonoidal :=
  (M.translation.exists_changeIso J).choose_spec.choose

theorem centralChange_preserved (J : BimoduleCategoryEquivalence C C
    M.fusionBimodule.carrier M.fusionBimodule.carrier) :
    M.translation.PreservedBy (reindexTranslation M.translation (centralChange.{u,z} M J)) J.functor :=
  (M.translation.exists_changeIso J).choose_spec.choose_spec

variable (N : PicardModule k C)
local notation "ProdPic" => M.product N

/-- The monoidal comparison induced by the actual chosen balanced pairing. -/
def productComparison : M.centralTransport ⋙ N.centralTransport ≅ (ProdPic).centralTransport :=
  (BimoduleTensorProduct.transportMap M.translation N.translation (ProdPic).translation
    (hasInverse.{u,z} (ProdPic)) (M.productTensor N)).val

instance productComparison_monoidal : (productComparison.{u,z} M N).hom.IsMonoidal :=
  (BimoduleTensorProduct.transportMap M.translation N.translation (ProdPic).translation
    (hasInverse.{u,z} (ProdPic)) (M.productTensor N)).property

/-- On pure tensors the comparison composes the two given central crossings. -/
theorem productComparison_spec :
    BimoduleTensorProduct.Realizes (M := M.fusionBimodule) (N := N.fusionBimodule)
      (P := (ProdPic).fusionBimodule) (M.productTensor N)
      M.translation N.translation (ProdPic).translation (productComparison.{u,z} M N) :=
  BimoduleTensorProduct.transportMap_spec M.translation N.translation (ProdPic).translation
    (hasInverse.{u,z} (ProdPic)) (M.productTensor N)

/-- An actual change of product induces exactly the horizontal composite on
central transports, conjugated by the comparison of the balanced pairing. -/
theorem isProductChange_iff
    (J : BimoduleCategoryEquivalence C C M.fusionBimodule.carrier M.fusionBimodule.carrier)
    (L : BimoduleCategoryEquivalence C C N.fusionBimodule.carrier N.fusionBimodule.carrier)
    (K : BimoduleCategoryEquivalence C C
      (ProdPic).fusionBimodule.carrier (ProdPic).fusionBimodule.carrier) :
    M.IsProductChange N J L K ↔
      (productComparison.{u,z} M N).hom ≫ (centralChange.{u,z} (ProdPic) K).hom =
        Functor.whiskerRight (centralChange.{u,z} M J).hom N.centralTransport ≫
        Functor.whiskerLeft M.centralTransport (centralChange.{u,z} N L).hom ≫
        (productComparison.{u,z} M N).hom := by
  let := M.fusionBimodule.functor_linear M.fusionBimodule J.functor
  let := N.fusionBimodule.functor_linear N.fusionBimodule L.functor
  let := (ProdPic).fusionBimodule.functor_linear (ProdPic).fusionBimodule K.functor
  exact (productComparison_spec.{u,z} M N).change_iff (productComparison_spec.{u,z} M N)
    (hasInverse.{u,z} (ProdPic)) (centralChange.{u,z} M J) (centralChange.{u,z} N L) (centralChange.{u,z} (ProdPic) K)
    J L K (centralChange_preserved.{u,z} M J) (centralChange_preserved.{u,z} N L)
      (centralChange_preserved.{u,z} (ProdPic) K)

/-- Every pair of bimodule automorphisms acts on the actual relative
product. The resulting equivalence is determined up to bimodule isomorphism. -/
theorem exists_productChange
    (J : BimoduleCategoryEquivalence C C M.fusionBimodule.carrier M.fusionBimodule.carrier)
    (L : BimoduleCategoryEquivalence C C N.fusionBimodule.carrier N.fusionBimodule.carrier) :
    ∃ K, M.IsProductChange N J L K ∧
      ∀ K', M.IsProductChange N J L K' → Nonempty (K.functor ≅ K'.functor) := by
  let v := productComparison.{u,z} M N
  let α := centralChange.{u,z} M J
  let β := centralChange.{u,z} N L
  let γ := v.symm ≪≫ Functor.isoWhiskerRight α N.centralTransport ≪≫
    Functor.isoWhiskerLeft M.centralTransport β ≪≫ v
  let : γ.hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal
    (v.inv ≫ Functor.whiskerRight α.hom N.centralTransport ≫
      Functor.whiskerLeft M.centralTransport β.hom ≫ v.hom))
  obtain ⟨K,hK⟩ := (ProdPic).translation.exists_changeEquivalence (hasInverse.{u,z} (ProdPic)) γ
  let := M.fusionBimodule.functor_linear M.fusionBimodule J.functor
  let := N.fusionBimodule.functor_linear N.fusionBimodule L.functor
  let := (ProdPic).fusionBimodule.functor_linear (ProdPic).fusionBimodule K.functor
  have hk : M.IsProductChange N J L K := by
    apply ((productComparison_spec.{u,z} M N).change_iff (productComparison_spec.{u,z} M N)
      (hasInverse.{u,z} (ProdPic)) α β γ J L K (centralChange_preserved.{u,z} M J)
        (centralChange_preserved.{u,z} N L) hK).mpr
    exact v.hom_inv_id_assoc _
  refine ⟨K,hk,fun K' hk' => ?_⟩
  have he : centralChange.{u,z} (ProdPic) K = centralChange.{u,z} (ProdPic) K' := by
    apply Iso.ext
    apply (cancel_epi v.hom).mp
    exact ((isProductChange_iff.{u,z} M N J L K).mp hk).trans
      ((isProductChange_iff.{u,z} M N J L K').mp hk').symm
  have hp := centralChange_preserved.{u,z} (ProdPic) K
  simp only [he] at hp
  exact (hasInverse.{u,z} (ProdPic)).translation_equivalence_unique hp
    (centralChange_preserved.{u,z} (ProdPic) K')

end CatLib.PicardModule
