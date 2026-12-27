/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:39:58 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardSectorAssociativity
public import CatLib.FusionCategory.Grading.PicardProductIso

/-! # Isomorphism invariance of Picard sector products

Monoidally isomorphic Picard-valued functors give equivalent systems of
relative products, including the comparison of the balanced pairings.
In particular replacing the neutral components by regular bimodules does
not change the product system up to such an equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u z

namespace FusionCenter.CoherentTransport
variable {k : Type*} [Field k] {C B : Type*} [Category* C] [Category* B]
    [BraidedFusionCategory k C] [MonoidalCategory B]
    {T : B ⥤ Center C ⥤ Center C} [∀ X, (T.obj X).Monoidal]
    (S : CoherentTransport T) {M N L M' N' L' : B}

/-- Transport on the center takes a commuting square of multiplication maps
to the corresponding square of natural transformations. -/
theorem mul_natural_of_square
    (a : M ⊗ N ⟶ L) (b : M' ⊗ N' ⟶ L') (f : M ⟶ M') (g : N ⟶ N') (h : L ⟶ L')
    (e : a ≫ h = (f ⊗ₘ g) ≫ b) :
    ((S.mul M N).hom ≫ T.map a) ≫ T.map h =
      Functor.whiskerRight (T.map f) (T.obj N) ≫ Functor.whiskerLeft (T.obj M') (T.map g) ≫
        (S.mul M' N').hom ≫ T.map b := by
  rw [Category.assoc, ← T.map_comp, e, T.map_comp]
  apply NatTrans.ext
  funext Z
  exact ((reassoc_of% (S.natural f g Z)) ((T.map b).app Z)).symm

end FusionCenter.CoherentTransport

namespace PicardModule
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (max z u)} [Category.{u} C] [BraidedFusionCategory k C]
    {G : Type*} [Group G] (nd : IsMugerNondegenerate C)
    (F D : Discrete G ⥤ PicardModule k C)
    [@Functor.Monoidal _ _ _ _ _ (monoidal k C nd) F]
    [@Functor.Monoidal _ _ _ _ _ (monoidal k C nd) D]
local notation "S" a => F.obj (Discrete.mk a)
local notation "R" a => D.obj (Discrete.mk a)

/-- A square of tensorators gives a balanced square of the actual sector
pairings, using the positive bimodule lift of each module equivalence. -/
theorem sectorTensor_map (a b : G)
    (e : ModuleEquivalence C (S a).carrier (R a).carrier)
    (d : ModuleEquivalence C (S b).carrier (R b).carrier)
    (p : ModuleEquivalence C (S (a*b)).carrier (R (a*b)).carrier)
    (h : letI := monoidal k C nd
         μ F (Discrete.mk a) (Discrete.mk b) ≫ ofEquivalence p =
           (ofEquivalence e ⊗ₘ ofEquivalence d) ≫ μ D (Discrete.mk a) (Discrete.mk b)) :
    (sectorTensor.{u,z} nd F a b).IsProductMap (sectorTensor.{u,z} nd D a b)
      ((S a).bimoduleEquivalence (R a) e) ((S b).bimoduleEquivalence (R b) d)
      ((S (a*b)).bimoduleEquivalence (R (a*b)) p) := by
  let := monoidal k C nd
  let J := (S a).bimoduleEquivalence (R a) e
  let L := (S b).bimoduleEquivalence (R b) d
  let K := (S (a*b)).bimoduleEquivalence (R (a*b)) p
  let := (S a).fusionBimodule.functor_linear (R a).fusionBimodule J.functor
  let := (S b).fusionBimodule.functor_linear (R b).fusionBimodule L.functor
  let := (S (a*b)).fusionBimodule.functor_linear (R (a*b)).fusionBimodule K.functor
  refine ((sectorTensor_realizes.{u,z} nd F a b).change_iff
    (sectorTensor_realizes.{u,z} nd D a b) (hasInverse.{u,z} _)
    ((S a).translation.changeIso (R a).translation J)
    ((S b).translation.changeIso (R b).translation L)
    ((S (a*b)).translation.changeIso (R (a*b)).translation K) J L K
    ((S a).translation.changeIso_preservedBy (R a).translation J)
    ((S b).translation.changeIso_preservedBy (R b).translation L)
    ((S (a*b)).translation.changeIso_preservedBy (R (a*b)).translation K)).mpr ?_
  exact (coherentTransport.{u,z} nd).mul_natural_of_square _ _ _ _ _ h

end PicardModule

namespace PicardModule
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {G : Type*} [Group G] {nd : IsMugerNondegenerate C}
    {F D : Discrete G ⥤ PicardModule k C}
    [@Functor.Monoidal _ _ _ _ _ (monoidal k C nd) F]
    [@Functor.Monoidal _ _ _ _ _ (monoidal k C nd) D]
    {H : Type u} [Group H] {ι : H →* G} {P Q : PicardMultiplication k H C}
local notation "S" a => F.obj (Discrete.mk a)
local notation "R" a => D.obj (Discrete.mk a)

/-- The balanced product system is independent up to isomorphism both
of the normalization and of the representative of the monoidal lift. -/
theorem IsSectorMultiplication.productIso (p : IsSectorMultiplication nd F ι P)
    (q : IsSectorMultiplication nd D ι Q)
    (w : letI := monoidal k C nd
         MonoidallyIsomorphic F D) : Nonempty (P.ProductIso Q) := by
  let := monoidal k C nd
  obtain ⟨J,h⟩ := p
  obtain ⟨L,t⟩ := q
  obtain ⟨i,hi⟩ := w
  choose v hv using fun g : G => ofEquivalence_surjective (i.hom.app (Discrete.mk g))
  let K (g : G) := (S g).bimoduleEquivalence (R g) (v g)
  have eq {a b c : G} (r : c = a*b) :
      (sectorTensorTo.{u,u+1} nd F r).IsProductMap (sectorTensorTo.{u,u+1} nd D r)
        (K a) (K b) (K c) := by
    subst c
    refine sectorTensor_map.{u,u+1} nd F D a b (v a) (v b) (v (a*b)) ?_
    rw [hv,hv,hv]
    exact NatTrans.IsMonoidal.tensor (τ := i.hom) (Discrete.mk a) (Discrete.mk b)
  let E (a : H) := ((J a).trans (K (ι a))).trans (L a).symm
  refine ⟨PicardMultiplication.ProductIso.ofEquivalent E (fun a b => ?_)⟩
  exact ((h a b).trans (eq (map_mul ι a b))).trans (t a b).symm

end PicardModule

end CatLib
