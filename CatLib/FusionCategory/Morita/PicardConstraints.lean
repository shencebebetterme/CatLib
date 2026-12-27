/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:31:59 +08:00
-/
module

public import CatLib.FusionCategory.Morita.PicardRelativeProduct

/-! # The structural isomorphisms of the Picard groupoid

The associator is exactly the class carrying a balanced reassociation.
The two unitors are characterized by comparison with the regular actions,
using a single identification of the unit with the regular bimodule.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory FusionCenter
open FiniteSemisimpleBimoduleCategory

universe u z
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (max z u)} [Category.{u} C] [BraidedFusionCategory k C]
    (nd : IsMugerNondegenerate C) (M N L : PicardModule k C)

local instance : M.fusionBimodule.rightActionDual.IsEquivalence :=
  (hasInverse.{u,z} M).rightActionDual_isEquivalence

/-- The associator agrees with the balanced reassociation on pure triples,
including its two balancing conditions and both outer actions. -/
theorem associator_iff_reassociation
    (e : ModuleEquivalence C ((M.product N).product L).carrier (M.product (N.product L)).carrier) :
    letI := monoidal k C nd
    let U := relativeProduct.{u,z} nd M N
    let V := relativeProduct.{u,z} nd (M.product N) L
    let W := relativeProduct.{u,z} nd N L
    let Q := relativeProduct.{u,z} nd M (N.product L)
    let J := ((M.product N).product L).bimoduleEquivalence (M.product (N.product L)) e
    (α_ M N L).hom = ofEquivalence e ↔
      ∃ i : U.tensor.obj.tripleLeft V.tensor.obj ⋙ J.functor.toFunctor ≅
          W.tensor.obj.tripleRight Q.tensor.obj,
        BalancedBifunctor.IsReassociation U.outer (V.outer.postcompose J.functor) W.outer Q.outer i := by
  let := monoidal k C nd
  let S := coherentTransport.{u,z} nd
  let X := (M.product N).product L
  let Y := M.product (N.product L)
  let J := X.bimoduleEquivalence Y e
  refine Iff.trans ?_ ((relativeProduct_realizes.{u,z} nd M N).reassociationAlong_iff
    (relativeProduct_realizes.{u,z} nd (M.product N) L) (relativeProduct_realizes.{u,z} nd N L)
    (relativeProduct_realizes.{u,z} nd M (N.product L)) (hasInverse.{u,z} Y)
    (X.translation.changeIso Y.translation J) J
    (X.translation.changeIso_preservedBy Y.translation J)).symm
  let T := transportFunctor.{u,z} k C
  change (α_ M N L).hom = ofEquivalence e ↔ ∀ Z,
    L.centralTransport.map ((S.mul M N).hom.app Z) ≫
      (S.mul (M.product N) L).hom.app Z ≫ (T.map (ofEquivalence e)).app Z =
        (S.mul N L).hom.app (M.centralTransport.obj Z) ≫ (S.mul M (N.product L)).hom.app Z
  constructor
  · intro h Z
    rw [← h]
    exact S.assoc M N L Z
  · intro h
    apply (transportFunctor_faithful.{u,z} nd).map_injective
    refine NatTrans.ext (funext fun Z => ?_)
    exact (cancel_epi ((S.mul (M.product N) L).hom.app Z)).mp
      ((cancel_epi (L.centralTransport.map ((S.mul M N).hom.app Z))).mp
        ((S.assoc M N L Z).trans (h Z).symm))

local notation "I" => regularRepresentative k C
local notation "Reg" => FiniteSemisimpleBimoduleCategory.regular k C

local instance : (Reg).rightActionDual.IsEquivalence :=
  regular_hasInverse.rightActionDual_isEquivalence

/-- A fixed identification of the tensor unit with the regular bimodule
realizing the prescribed central unit. -/
theorem exists_unitEquivalence :
    letI := monoidal k C nd
    ∃ J : BimoduleCategoryEquivalence C C (I).fusionBimodule.carrier (Reg).carrier,
      (I).translation.PreservedBy
        (reindexTranslation (P := Reg) (CentralTranslationComparison.regularIdentity C)
          (coherentTransport.{u,z} nd).unit) J.functor := by
  let := monoidal k C nd
  exact (hasInverse.{u,z} I).exists_equivalence_preserving (I).translation _
    (regularRepresentative_equivalence k C)

/-- The same identification works in the two unit squares. -/
def unitEquivalence : BimoduleCategoryEquivalence C C (I).fusionBimodule.carrier (Reg).carrier :=
  (exists_unitEquivalence.{u,z} nd).choose

/-- The left unitor is the class comparing the normalized pairing with the left action. -/
theorem leftUnitor_iff_isProductMap
    (e : ModuleEquivalence C ((I).product M).carrier M.carrier) :
    letI := monoidal k C nd
    (λ_ M).hom = ofEquivalence e ↔
      (relativeProduct.{u,z} nd (I) M).IsProductMap
        M.fusionBimodule.regularLeftProduct
        (unitEquivalence.{u,z} nd) (.refl C C M.fusionBimodule.carrier)
        (((I).product M).bimoduleEquivalence M e) := by
  let := monoidal k C nd
  let S := coherentTransport.{u,z} nd
  let X := (I).product M
  let K := X.bimoduleEquivalence M e
  refine Iff.trans ?_ ((relativeProduct_realizes.{u,z} nd (I) M).leftUnit_iff
    (hasInverse.{u,z} M) S.unit (X.translation.changeIso M.translation K)
    (unitEquivalence.{u,z} nd) K (exists_unitEquivalence.{u,z} nd).choose_spec
    (X.translation.changeIso_preservedBy M.translation K)).symm
  let T := transportFunctor.{u,z} k C
  change (λ_ M).hom = ofEquivalence e ↔ ∀ Z,
    (S.mul (I) M).hom.app Z ≫ (T.map (ofEquivalence e)).app Z =
      M.centralTransport.map (S.unit.hom.app Z)
  constructor
  · intro h Z
    rw [← h]
    exact S.left M Z
  · intro h
    apply (transportFunctor_faithful.{u,z} nd).map_injective
    refine NatTrans.ext (funext fun Z => ?_)
    exact (cancel_epi ((S.mul (I) M).hom.app Z)).mp ((S.left M Z).trans (h Z).symm)

/-- The right unitor is the class comparing the normalized pairing with the right action. -/
theorem rightUnitor_iff_isProductMap
    (e : ModuleEquivalence C (M.product (I)).carrier M.carrier) :
    letI := monoidal k C nd
    (ρ_ M).hom = ofEquivalence e ↔
      (relativeProduct.{u,z} nd M (I)).IsProductMap
        M.fusionBimodule.regularRightProduct
        (.refl C C M.fusionBimodule.carrier) (unitEquivalence.{u,z} nd)
        ((M.product (I)).bimoduleEquivalence M e) := by
  let := monoidal k C nd
  let S := coherentTransport.{u,z} nd
  let X := M.product (I)
  let K := X.bimoduleEquivalence M e
  refine Iff.trans ?_ ((relativeProduct_realizes.{u,z} nd M (I)).rightUnit_iff
    (hasInverse.{u,z} M) S.unit (X.translation.changeIso M.translation K)
    (unitEquivalence.{u,z} nd) K (exists_unitEquivalence.{u,z} nd).choose_spec
    (X.translation.changeIso_preservedBy M.translation K)).symm
  let T := transportFunctor.{u,z} k C
  change (ρ_ M).hom = ofEquivalence e ↔ ∀ Z,
    (S.mul M (I)).hom.app Z ≫ (T.map (ofEquivalence e)).app Z =
      S.unit.hom.app (M.centralTransport.obj Z)
  constructor
  · intro h Z
    rw [← h]
    exact S.right M Z
  · intro h
    apply (transportFunctor_faithful.{u,z} nd).map_injective
    refine NatTrans.ext (funext fun Z => ?_)
    exact (cancel_epi ((S.mul M (I)).hom.app Z)).mp ((S.right M Z).trans (h Z).symm)

end CatLib.PicardModule
