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

/-- Represent any triangle of Picard modules by a module equivalence. -/
def triangleEquivalence (M N X : PicardModule k C) (v : M.product N ⟶ X) :
    ModuleEquivalence C (M.product N).carrier X.carrier :=
  (ofEquivalence_surjective (M := M.product N) (N := X) v).choose

omit [CharZero k] in
theorem triangleEquivalence_spec (M N X : PicardModule k C) (v : M.product N ⟶ X) :
    ofEquivalence (triangleEquivalence.{u,z} M N X v) = v :=
  (ofEquivalence_surjective (M := M.product N) (N := X) v).choose_spec

/-- The balanced product represented by a triangle with arbitrary output. -/
def triangleProduct (M N X : PicardModule k C) (v : M.product N ⟶ X) :
    BimoduleTensorProduct.{u,max z u} k C C C M.fusionBimodule.carrier
      N.fusionBimodule.carrier X.fusionBimodule.carrier := by
  let K := (M.product N).bimoduleEquivalence X (triangleEquivalence.{u,z} M N X v)
  letI := (M.product N).fusionBimodule.functor_linear X.fusionBimodule K.functor
  exact (relativeProduct.{u,z} nd M N).ofTargetEquivalence K

/-- The tensorator represented by an actual equivalence of left modules. -/
def sectorEquivalence (a b : G) :
    ModuleEquivalence C ((S a).product (S b)).carrier (S (a*b)).carrier :=
  letI := monoidal k C nd
  triangleEquivalence.{u,z} (S a) (S b) (S (a*b)) (μ F (Discrete.mk a) (Discrete.mk b))

theorem sectorEquivalence_spec (a b : G) :
    letI := monoidal k C nd
    ofEquivalence (sectorEquivalence.{u,z} nd F a b) = μ F (Discrete.mk a) (Discrete.mk b) :=
  letI := monoidal k C nd
  triangleEquivalence_spec.{u,z} (S a) (S b) (S (a*b)) (μ F (Discrete.mk a) (Discrete.mk b))

/-- Push the universal pairing forward by the positive bimodule lift
of the tensorator. -/
def sectorTensor (a b : G) :
    BimoduleTensorProduct.{u,max z u} k C C C (S a).fusionBimodule.carrier
      (S b).fusionBimodule.carrier (S (a*b)).fusionBimodule.carrier := by
  let := monoidal k C nd
  exact triangleProduct.{u,z} nd (S a) (S b) (S (a*b)) (μ F (Discrete.mk a) (Discrete.mk b))

include nd in
/-- A monoidal action carries the unit to the neutral Picard class. -/
theorem sector_one_cls : (S (1 : G)).cls = 1 := by
  let := monoidal k C nd
  have h : (regularRepresentative k C).cls = (S (1 : G)).cls :=
    (nonempty_hom_iff (regularRepresentative k C) (S (1 : G))).mp ⟨ε F⟩
  exact h.symm.trans (regularRepresentative_class k C)

include nd in
/-- The unit constraint exhibits the neutral sector as regular. -/
theorem sector_regular :
    Nonempty (BimoduleCategoryEquivalence C C (S (1 : G)).fusionBimodule.carrier C) :=
  regular_of_class_eq_one _ (sector_one_cls.{u,z} nd F)

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {G : Type*} [Group G] (nd : IsMugerNondegenerate C)
    (F : Discrete G ⥤ PicardModule k C) [@Functor.Monoidal _ _ _ _ _ (monoidal k C nd) F]
    {H : Type u} [Group H] (ι : H →* G)
open scoped Classical

/-- Use the regular bimodule on the class of the unit, so that
restriction to any group has the prescribed neutral sector. -/
def normalizedPiece (M : PicardModule k C) : FiniteSemisimpleBimoduleCategory.{u+1,u} k C C :=
  if M.cls = 1 then FiniteSemisimpleBimoduleCategory.regular k C else M.fusionBimodule

omit [CharZero k] in
theorem normalizedPiece_regular {M : PicardModule k C} (h : M.cls = 1) :
    normalizedPiece M = FiniteSemisimpleBimoduleCategory.regular k C := ite_eq_left h

omit [CharZero k] in
theorem normalizedPiece_invertible (M : PicardModule k C) :
    (normalizedPiece M).HasInverse := by
  unfold normalizedPiece
  split
  · exact FiniteSemisimpleBimoduleCategory.regular_hasInverse
  · exact hasInverse.{u,u+1} M

/-- The selected identification of an edge with the original sector. -/
def normalizedPieceEquiv (M : PicardModule k C) :
    BimoduleCategoryEquivalence C C (normalizedPiece M).carrier M.fusionBimodule.carrier := by
  by_cases h : M.cls = 1
  · rw [normalizedPiece_regular h]
    exact (regular_of_class_eq_one M h).some.symm
  · rw [show normalizedPiece M = M.fusionBimodule from ite_eq_right h]
    exact .refl C C _

section
variable (M N X : PicardModule k C)
    (q : BimoduleTensorProduct.{u,u+1} k C C C M.fusionBimodule.carrier
      N.fusionBimodule.carrier X.fusionBimodule.carrier)
local notation "J" => normalizedPieceEquiv

/-- The balanced product after changing the three edge representatives. -/
def normalizedProduct :
    BimoduleTensorProduct.{u,u+1} k C C C (normalizedPiece M).carrier
      (normalizedPiece N).carrier (normalizedPiece X).carrier := by
  let := (normalizedPiece M).functor_linear M.fusionBimodule (J M).functor
  let := (normalizedPiece N).functor_linear N.fusionBimodule (J N).functor
  let := X.fusionBimodule.functor_linear (normalizedPiece X) (J X).symm.functor
  exact (q.ofSourceEquivalence (J M) (J N)).ofTargetEquivalence
    (J X).symm

omit [CharZero k] in
theorem normalizedProduct_map :
    (normalizedProduct M N X q).IsProductMap q
      (J M) (J N) (J X) := by
  let := (normalizedPiece M).functor_linear M.fusionBimodule (J M).functor
  let := (normalizedPiece N).functor_linear N.fusionBimodule (J N).functor
  let := X.fusionBimodule.functor_linear (normalizedPiece X) (J X).symm.functor
  let := (normalizedPiece X).functor_linear X.fusionBimodule (J X).functor
  exact BimoduleTensorProduct.IsProductMap.transport _ _ _ _

end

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
  let P : PicardMultiplication k H C :=
    { piece a := normalizedPiece (A a)
      one := normalizedPiece_regular (by rw [map_one]; exact sector_one_cls.{u,u+1} nd F)
      product a b := normalizedProduct (A a) (A b) (A (a*b)) (restrictedTensor nd F ι a b) }
  exact ⟨P,fun a => normalizedPieceEquiv (A a),fun a b =>
    normalizedProduct_map _ _ _ (restrictedTensor nd F ι a b)⟩

end CatLib.PicardModule
