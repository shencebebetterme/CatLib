/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:32:25 +08:00
-/
module

public import CatLib.FusionCategory.Morita.PicardLift
public import CatLib.FusionCategory.Morita.PicardRelativeProduct
public import CatLib.FusionCategory.Grading.PicardMultiplication
public import CatLib.TensorCategory.Center.PicardBimoduleFunctor

/-! # Relative products of the sectors of a Picard-valued action

A tensorator identifies the relative Deligne product of two sectors with
the sector in the product degree. We transport these very pairings to a
normalized system, replacing the neutral sector by the regular bimodule.
The comparison retains the balancing and both outer module actions.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u z

section

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (max z u)} [Category.{u} C] [BraidedFusionCategory k C]
    {G : Type*} [Group G] (nd : IsMugerNondegenerate C)
    (F : Discrete G ⥤ PicardModule k C) [@Functor.Monoidal _ _ _ _ _ (monoidal k C nd) F]

local notation "S" a => F.obj (Discrete.mk a)

/-- The tensorator represented by an actual equivalence of left modules. -/
def sectorEquivalence (a b : G) :
    ModuleEquivalence C ((S a).product (S b)).carrier (S (a*b)).carrier :=
  letI := monoidal k C nd
  (ofEquivalence_surjective (M := (S a).product (S b)) (N := S (a*b))
    (μ F (Discrete.mk a) (Discrete.mk b))).choose

theorem sectorEquivalence_spec (a b : G) :
    letI := monoidal k C nd
    ofEquivalence (sectorEquivalence.{u,z} nd F a b) = μ F (Discrete.mk a) (Discrete.mk b) :=
  letI := monoidal k C nd
  (ofEquivalence_surjective (M := (S a).product (S b)) (N := S (a*b))
    (μ F (Discrete.mk a) (Discrete.mk b))).choose_spec

/-- Push the universal pairing forward by the positive bimodule lift
of the tensorator. -/
def sectorTensor (a b : G) :
    BimoduleTensorProduct.{u,max z u} k C C C (S a).fusionBimodule.carrier
      (S b).fusionBimodule.carrier (S (a*b)).fusionBimodule.carrier := by
  let K := ((S a).product (S b)).bimoduleEquivalence (S (a*b)) (sectorEquivalence.{u,z} nd F a b)
  letI := ((S a).product (S b)).fusionBimodule.functor_linear (S (a*b)).fusionBimodule K.functor
  exact (relativeProduct.{u,z} nd (S a) (S b)).ofTargetEquivalence K

include nd in
/-- The unit constraint exhibits the neutral sector as regular. -/
theorem sector_regular :
    Nonempty (BimoduleCategoryEquivalence C C (S (1 : G)).fusionBimodule.carrier C) := by
  let := monoidal k C nd
  have h : (regularRepresentative k C).cls = (S (1 : G)).cls :=
    (nonempty_hom_iff (regularRepresentative k C) (S (1 : G))).mp ⟨ε F⟩
  exact regular_of_class_eq_one _ (h.symm.trans (regularRepresentative_class k C))

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {G : Type*} [Group G] (nd : IsMugerNondegenerate C)
    (F : Discrete G ⥤ PicardModule k C) [@Functor.Monoidal _ _ _ _ _ (monoidal k C nd) F]
    {H : Type u} [Group H] (ι : H →* G)
local notation "A" a => F.obj (Discrete.mk (ι a))

/-- Restrict the sectors along a group homomorphism. In particular the
index group may be lowered from its universe lift. -/
def restrictedTensor (a b : H) :
    BimoduleTensorProduct.{u,u+1} k C C C (A a).fusionBimodule.carrier
      (A b).fusionBimodule.carrier (A (a*b)).fusionBimodule.carrier := by
  rw [map_mul]
  exact sectorTensor.{u,u+1} nd F (ι a) (ι b)

/-- The normalized multiplication has the same relative products as the
original action via simultaneous equivalences in all three degrees. -/
theorem exists_sectorMultiplication :
    ∃ (P : PicardMultiplication k H C)
      (J : ∀ a : H, BimoduleCategoryEquivalence C C (P.piece a).carrier (A a).fusionBimodule.carrier),
      ∀ a b, (P.product a b).IsProductMap (restrictedTensor nd F ι a b)
        (J a) (J b) (J (a*b)) := by
  classical
  let M (a : H) := if a = 1 then FiniteSemisimpleBimoduleCategory.regular k C
    else (A a).fusionBimodule
  have e (a : H) :
      Nonempty (BimoduleCategoryEquivalence C C (M a).carrier (A a).fusionBimodule.carrier) := by
    by_cases h : a = 1
    · subst a
      rw [show M (1 : H) = FiniteSemisimpleBimoduleCategory.regular k C from ite_eq_left rfl, map_one]
      exact ⟨(sector_regular.{u,u+1} nd F).some.symm⟩
    · rw [show M a = (A a).fusionBimodule from ite_eq_right h]
      exact ⟨.refl C C _⟩
  let J (a : H) := (e a).some
  let := fun a => (M a).functor_linear (A a).fusionBimodule (J a).functor
  let := fun a => (A a).fusionBimodule.functor_linear (M a) (J a).symm.functor
  let P : PicardMultiplication k H C :=
    { piece := M
      one := ite_eq_left rfl
      product a b := ((restrictedTensor nd F ι a b).ofSourceEquivalence
        (J a) (J b)).ofTargetEquivalence (J (a*b)).symm }
  exact ⟨P,J, fun a b => BimoduleTensorProduct.IsProductMap.transport _ _ _ _⟩

end CatLib.PicardModule
