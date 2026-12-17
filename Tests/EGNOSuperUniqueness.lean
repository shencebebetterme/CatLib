/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:42:53 +08:00
-/
import CatLib.TensorCategory.Tannaka.SuperFiniteUniqueness
import CatLib.TensorCategory.Tannaka.TensorGeneratedUniqueness

open CategoryTheory Limits CatLib CatLib.Tannaka
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

universe u
variable {k : Type u} [Field k] [NeZero (2 : k)] [IsAlgClosed k]
  {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {F G : C ⥤ ModuleCat.{u} k} [F.Monoidal] [G.Monoidal]
  {z : TensorAut F} {t : TensorAut G}

example [FiniteAbelianCategory k C] (hF : IsSuperFiberFunctor F z)
    (hG : IsSuperFiberFunctor G t) :
    ∃ e : F ≅ G, e.hom.IsMonoidal ∧ ∀ X,
      z.asIso.hom.hom.app X ≫ e.hom.app X = e.hom.app X ≫ t.asIso.hom.hom.app X :=
  hF.exists_evenIso_of_finite hG

example [EssentiallySmall.{u} C] {P : ObjectProperty C} [Finite {X // P X}]
    (hF : IsSuperFiberFunctor F z) (hG : IsSuperFiberFunctor G t) (hP : TensorGeneratedBy P) :
    ∃ e : F ≅ G, e.hom.IsMonoidal ∧ ∀ X,
      z.asIso.hom.hom.app X ≫ e.hom.app X = e.hom.app X ≫ t.asIso.hom.hom.app X :=
  hF.exists_evenIso_of_tensorGenerated hG hP

#print axioms SignedCoefficients.exists_commutative_quotient
#print axioms SignedCoefficients.exists_character
#print axioms MixedCoefficients.character_even
#print axioms MixedCoefficients.signed
#print axioms IsSuperFiberFunctor.exists_evenIso_of_represented
#print axioms IsSuperFiberFunctor.exists_evenIso_of_finite
#print axioms MatrixCoefficient.Mixed.nontrivial
#print axioms MatrixCoefficient.Mixed.exists_evenIso
#print axioms MatrixCoefficient.Mixed.finiteType_of_tensorGenerated
#print axioms IsSuperFiberFunctor.exists_evenIso_of_tensorGenerated
