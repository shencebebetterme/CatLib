/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:30:36 +08:00
-/
module

public import CatLib.FusionCategory.Morita.PicardCoherentTransport

/-! # Relative tensor products for the Picard groupoid

A simultaneous choice of product comparisons on the center determines
relative tensor products realizing them. The tensor on arrows can then be
tested by the universal balanced pairing.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory FusionCenter
open FiniteSemisimpleBimoduleCategory

universe u z
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (max z u)} [Category.{u} C] [BraidedFusionCategory k C]
    (nd : IsMugerNondegenerate C)
local notation "E" => CategoryTheory.Equivalence.functor (boundaryEquivalence k C nd)
local notation "R" => reverseBraided (A := C)
local notation "I" => regularRepresentative k C

include nd in
/-- Negative transport recovers any arrow of the Picard groupoid. -/
theorem transportFunctor_faithful : (transportFunctor.{u,z} k C).Faithful where
  map_injective {M N} f g e := by
    obtain ⟨s, _, h⟩ := exists_negativeSection.{u,z} k C nd
    apply (BraidedAut.action E).map_injective
    refine NatTrans.ext (funext fun X => ?_)
    have t := (h f X).trans (h g X).symm
    rw [e] at t
    exact (R).map_injective (((transportFunctor.{u,z} k C).obj N).map_injective
      ((cancel_mono ((s N).hom.app X)).mp ((cancel_epi _).mp t)))

/-- Coherent comparison on the center of the representatives of `boundaryEquivalence`. -/
def coherentTransport :
    letI := monoidal k C nd
    CoherentTransport (transportFunctor.{u,z} k C) :=
  (exists_coherentTransport.{u,z} k C nd).choose

/-- The positive section comparison cancels each central crossing. -/
theorem coherentTransport_normalized :
    letI := monoidal k C nd
    ∃ p : BraidedAut.SectionIso (transportFunctor.{u,z} k C) (Center.ofBraided C)
      (BraidedAut.trivial (PicardModule k C) k C), (coherentTransport.{u,z} nd).Matches p ∧
        NormalizedPositive.{u,z} k C p :=
  (exists_coherentTransport.{u,z} k C nd).choose_spec.1

/-- Positive transport restricts coherently to the trivial action. -/
theorem coherentTransport_positive :
    letI := monoidal k C nd
    ∃ p : BraidedAut.SectionIso (transportFunctor.{u,z} k C) (Center.ofBraided C)
      (BraidedAut.trivial (PicardModule k C) k C), (coherentTransport.{u,z} nd).Matches p := by
  let := monoidal k C nd
  obtain ⟨p,h,_⟩ := coherentTransport_normalized.{u,z} nd
  exact ⟨p,h⟩

/-- Negative transport restricts coherently to the boundary action. -/
theorem coherentTransport_negative :
    letI := monoidal k C nd
    letI := boundaryMonoidal k C nd
    ∃ n : BraidedAut.SectionIso (transportFunctor.{u,z} k C) R E,
      (coherentTransport.{u,z} nd).Matches n :=
  (exists_coherentTransport.{u,z} k C nd).choose_spec.2

variable (M N : PicardModule k C)

/-- For the chosen product object there exists a pairing realizing the coherent comparison. -/
theorem exists_relativeProduct :
    letI := monoidal k C nd
    ∃ U : BimoduleTensorProduct.{u,max z u} k C C C
      M.fusionBimodule.carrier N.fusionBimodule.carrier (M.product N).fusionBimodule.carrier,
      U.Realizes M.translation N.translation (M.product N).translation
        ((coherentTransport.{u,z} nd).mul M N) := by
  let := monoidal k C nd
  exact (M.productTensor N).exists_realizing_product M.translation N.translation
    (M.product N).translation ((coherentTransport.{u,z} nd).mul M N) (hasInverse.{u,z} _)

/-- The normalized universal balanced pairing, on the same product object. -/
def relativeProduct : BimoduleTensorProduct.{u,max z u} k C C C
    M.fusionBimodule.carrier N.fusionBimodule.carrier (M.product N).fusionBimodule.carrier :=
  (exists_relativeProduct.{u,z} nd M N).choose

theorem relativeProduct_realizes :
    letI := monoidal k C nd
    (relativeProduct.{u,z} nd M N).Realizes M.translation N.translation
      (M.product N).translation ((coherentTransport.{u,z} nd).mul M N) :=
  (exists_relativeProduct.{u,z} nd M N).choose_spec

variable {M N} {M' N' : PicardModule k C}

/-- Characterization of the tensor of *any* two arrows by the balanced square.
The universal product is chosen once for each pair of objects. -/
theorem tensorHom_iff_isProductMap
    (e : ModuleEquivalence C M.carrier M'.carrier)
    (d : ModuleEquivalence C N.carrier N'.carrier)
    (b : ModuleEquivalence C (M.product N).carrier (M'.product N').carrier) :
    letI := monoidal k C nd
    ofEquivalence e ⊗ₘ ofEquivalence d = ofEquivalence b ↔
      (relativeProduct.{u,z} nd M N).IsProductMap (relativeProduct.{u,z} nd M' N')
        (M.bimoduleEquivalence M' e) (N.bimoduleEquivalence N' d)
        ((M.product N).bimoduleEquivalence (M'.product N') b) := by
  let := monoidal k C nd
  let S := coherentTransport.{u,z} nd
  let T := transportFunctor.{u,z} k C
  let J := M.bimoduleEquivalence M' e
  let L := N.bimoduleEquivalence N' d
  let K := (M.product N).bimoduleEquivalence (M'.product N') b
  let := M.fusionBimodule.functor_linear M'.fusionBimodule J.functor
  let := N.fusionBimodule.functor_linear N'.fusionBimodule L.functor
  let := (M.product N).fusionBimodule.functor_linear (M'.product N').fusionBimodule K.functor
  have t : (relativeProduct.{u,z} nd M N).IsProductMap
      (relativeProduct.{u,z} nd M' N') J L K ↔
      (S.mul M N).hom ≫ T.map (ofEquivalence b) =
        Functor.whiskerRight (T.map (ofEquivalence e)) N.centralTransport ≫
        Functor.whiskerLeft M'.centralTransport (T.map (ofEquivalence d)) ≫
          (S.mul M' N').hom :=
    (relativeProduct_realizes.{u,z} nd M N).change_iff
      (relativeProduct_realizes.{u,z} nd M' N') (hasInverse.{u,z} _)
      (M.translation.changeIso M'.translation J) (N.translation.changeIso N'.translation L)
      ((M.product N).translation.changeIso (M'.product N').translation K) J L K
      (M.translation.changeIso_preservedBy M'.translation J)
      (N.translation.changeIso_preservedBy N'.translation L)
      ((M.product N).translation.changeIso_preservedBy (M'.product N').translation K)
  have w : Functor.whiskerRight (T.map (ofEquivalence e)) N.centralTransport ≫
      Functor.whiskerLeft M'.centralTransport (T.map (ofEquivalence d)) ≫ (S.mul M' N').hom =
        (S.mul M N).hom ≫ T.map (ofEquivalence e ⊗ₘ ofEquivalence d) :=
    NatTrans.ext (funext (S.natural (ofEquivalence e) (ofEquivalence d)))
  exact (show ofEquivalence e ⊗ₘ ofEquivalence d = ofEquivalence b ↔
    (S.mul M N).hom ≫ T.map (ofEquivalence b) = _ from
      ⟨fun h => (congrArg (fun f => (S.mul M N).hom ≫ T.map f) h.symm).trans w.symm,
       fun h => (transportFunctor_faithful.{u,z} nd).map_injective
        ((cancel_epi (S.mul M N).hom).mp (h.trans w).symm)⟩).trans t.symm

end CatLib.PicardModule
