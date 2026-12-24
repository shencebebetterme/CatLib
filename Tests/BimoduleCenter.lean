/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:43:52 +08:00
-/
import papers.P2001_Schauenburg_MonoidalCenterAndBimodules.Main

/-! # Equivalence of the monoidal centers before and after passing to bimodules -/

noncomputable section
open CategoryTheory Category Limits MonoidalCategory CatLib CatLib.BimoduleCenter

variable {C : Type*} [Category* C] [MonoidalCategory C] (A : C) [MonObj A]

section
variable [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

example : (inductionFunctor A).Braided := inferInstance

example (Z : Center C) : ((inductionFunctor A).obj Z).1.X = Z.1 ⊗ A := rfl

example {Z W : Center C} (f : Z ⟶ W) :
    ((inductionFunctor A).map f).f.hom = f.f ▷ A :=
  BimoduleCenter.map_eq A f

example (Z W : Center C) :
    ((generator A Z ⊗ₘ generator A W) ≫ q (inducedModule A Z) (inducedModule A W)) ≫
        (Functor.LaxMonoidal.μ (inductionFunctor A) Z W).f.hom = generator A (Z ⊗ W) :=
  tensor_generator A Z W

variable [HasEqualizers C]

example (B : Center C) [MonObj B]
    [PreservesLimitsOfShape WalkingParallelPair (tensorLeft (Schauenburg.carrier B))]
    [(tensorLeft (Schauenburg.carrier B)).ReflectsIsomorphisms] :
    BraidedEquivalence (Center C) (Center (Modules (Schauenburg.carrier B))) :=
  centralAlgebraEquivalence B

variable [PreservesLimitsOfShape WalkingParallelPair (tensorLeft A)]
    [(tensorLeft A).ReflectsIsomorphisms]

example [BraidedCategory C] : BraidedEquivalence (Center C) (Center (Modules A)) :=
  braidedBaseEquivalence A

example (m : MiddleMono A) : (inductionFunctor A).FullyFaithful := fullyFaithful A m

variable [PreservesLimitsOfShape WalkingParallelPair (tensorRight A)]
    [(tensorRight A).ReflectsIsomorphisms]

example : (inductionFunctor A).FullyFaithful := fullyFaithfulFlat A

example (m : UnitCovers A) : BraidedEquivalence (Center (Modules A)) (Center C) :=
  (coverEquivalence A m).symm

example (m : MiddleMono A) (P : Center (Modules A)) :
    ((BimoduleCenter.equivalence A m).equiv.inverse.obj P).1 =
      equalizer (coaction P) (Frobenius.Hochschild.insertLeft A P.1.X) := rfl

example (m : MiddleMono A) {P Q : Center (Modules A)} (u : P ⟶ Q) :
    ((BimoduleCenter.equivalence A m).equiv.inverse.map u).f ≫ inclusion Q =
      inclusion P ≫ u.f.hom := descent_map A m u

end

section
variable [RigidCategory C] [Abelian C] [MonoidalPreadditive C] [Simple (𝟙_ C)]

example (h : ¬ IsZero A) : BraidedEquivalence (Center C) (Center (Modules A)) :=
  nonzeroEquivalence A h

example (k : Type*) [CommSemiring k] [Linear k C] [MonoidalLinear k C] (h : ¬ IsZero A) :
    LinearBraidedEquivalence k (Center C) (Center (Modules A)) :=
  nonzeroLinearEquivalence k A h

end

#print axioms BimoduleCenter.inducedModule
#print axioms BimoduleCenter.induce
#print axioms BimoduleCenter.induction_presents
#print axioms BimoduleCenter.inductionFunctor
#print axioms BimoduleCenter.map_eq
#print axioms BimoduleCenter.braided
#print axioms BimoduleCenter.unit_generator
#print axioms BimoduleCenter.tensor_generator
#print axioms BimoduleCenter.test_eval
#print axioms BimoduleCenter.test_product
#print axioms BimoduleCenter.coaction
#print axioms BimoduleCenter.counit
#print axioms BimoduleCenter.coassociativity
#print axioms BimoduleCenter.fixed_left
#print axioms BimoduleCenter.fixed_right
#print axioms BimoduleCenter.fixedEqualizer
#print axioms BimoduleCenter.recovered_swap
#print axioms BimoduleCenter.recovered_isIso
#print axioms BimoduleCenter.Presents.homEquiv
#print axioms BimoduleCenter.fullyFaithful
#print axioms BimoduleCenter.fullyFaithfulFlat
#print axioms BimoduleCenter.UnitCovers
#print axioms BimoduleCenter.recovered_product_cover
#print axioms BimoduleCenter.coverEquivalence
#print axioms BimoduleCenter.MiddleMono
#print axioms BimoduleCenter.middle_of_split
#print axioms BimoduleCenter.descentFunctor
#print axioms BimoduleCenter.descent_map
#print axioms BimoduleCenter.comparison_generator
#print axioms BimoduleCenter.equivalence
#print axioms BimoduleCenter.linearEquivalence
#print axioms BimoduleCenter.braidedBaseEquivalence
#print axioms BimoduleCenter.centralAlgebraEquivalence
#print axioms BimoduleCenter.rigidEquivalence
#print axioms BimoduleCenter.monicEquivalence
#print axioms BimoduleCenter.nonzeroEquivalence
#print axioms BimoduleCenter.nonzeroLinearEquivalence
