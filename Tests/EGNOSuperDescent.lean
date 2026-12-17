/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:10:30 +08:00
-/
import CatLib.TensorCategory.Tannaka.SuperDescent

open CategoryTheory Limits CatLib CatLib.Tannaka
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

universe u
variable {k : Type u} [Field k] [NeZero (2 : k)] [IsAlgClosed k]
  {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {F G : C ⥤ ModuleCat.{u} k} [F.Monoidal] [G.Monoidal]
  {z : TensorAut F} {t : TensorAut G}

example [EssentiallySmall.{u} C] (hF : IsSuperFiberFunctor F z)
    (hG : IsSuperFiberFunctor G t) :
    ∃ e : F ≅ G, e.hom.IsMonoidal ∧ ∀ X,
      z.asIso.hom.hom.app X ≫ e.hom.app X = e.hom.app X ≫ t.asIso.hom.hom.app X :=
  hF.exists_evenIso_of_essentiallySmall hG

#print axioms Affine.common_point_of_same_nilpotents
#print axioms Affine.CharacterCover.exists_character
#print axioms Affine.lift_character
#print axioms Affine.character_of_stages
#print axioms nilpotent_of_mem_sandwichIdeal
#print axioms SignedCoefficients.commutative_reduction
#print axioms SignedCoefficients.character_of_stages
#print axioms MatrixCoefficient.Mixed.stage_finite
#print axioms MatrixCoefficient.Mixed.stage_induction
#print axioms MatrixCoefficient.Mixed.OnWords.isIso
#print axioms MatrixCoefficient.Mixed.realize
#print axioms MatrixCoefficient.Mixed.stageMap_bijective
#print axioms MatrixCoefficient.Mixed.extend_character
#print axioms MatrixCoefficient.Mixed.exists_character
#print axioms IsSuperFiberFunctor.exists_evenIso_of_essentiallySmall
