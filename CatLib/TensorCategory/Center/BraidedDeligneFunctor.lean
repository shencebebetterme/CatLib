/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:15:45 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.DeligneBraidedDescent
public import CatLib.TensorCategory.Center.PairExtension
public import CatLib.TensorCategory.RightExactTensorFunctor

/-! # The canonical braided tensor functor to the center (EGNO 8.6.1)

The Deligne product has the original braiding on the first factor and the
reversed braiding on the second. Its exterior functor compares the two
factorwise tensor products with the tensor product in the chosen model.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v
variable (k : Type*) [Field k] (C : Type u) [Category.{v} C] [MultitensorCategory k C]
    [BraidedCategory C] {P : Type*} [Category* P] [MultitensorCategory k P] [BraidedCategory P]
    (T : DeligneTensorProduct.{v,max u v} k C C P)

attribute [local instance] pairSourceBraiding centerRigid Abelian.hasFiniteBiproducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts
variable [T.tensor.obj.Braided]

/-- The extension of the positive and negative central lifts is braided,
for any braided monoidal model of the Deligne product. -/
@[instance_reducible] def centerLiftBraided : (centerLift k C T).Braided := by
  let : (centerLift k C T).Linear k := (T.lift (centralPairBilinear k C)).property.2
  let : PreservesFiniteColimits (centerLift k C T) := (T.lift (centralPairBilinear k C)).property.1
  let : (centerLift k C T).Additive := Functor.additive_of_preservesBinaryBiproducts _
  let h := pairFunctorBraided C
  exact T.braidedOfExterior (centerLift k C T) (pairFunctor C) (T.liftIso (centralPairBilinear k C))
    (Functor.LaxBraided.braided (F := T.tensor.obj)) h.braided

/-- On an exterior pair the lift is the product of the two half-braidings. -/
def centerLiftIso : T.tensor.obj ⋙ centerLift k C T ≅ pairFunctor C :=
  T.liftIso (centralPairBilinear k C)

/-- The comparison on all exterior pairs is a monoidal natural isomorphism. -/
theorem centerLiftIso_isMonoidal :
    letI := centerLiftBraided k C T
    (centerLiftIso k C T).hom.IsMonoidal := by
  let : (centerLift k C T).Linear k := (T.lift (centralPairBilinear k C)).property.2
  let : PreservesFiniteColimits (centerLift k C T) := (T.lift (centralPairBilinear k C)).property.1
  let : (centerLift k C T).Additive := Functor.additive_of_preservesBinaryBiproducts _
  exact T.monoidalOfExterior_isMonoidal (centerLift k C T) (pairFunctor C) (T.liftIso (centralPairBilinear k C))

/-- For a simple-unit domain and nonzero target, the same functor is exact
and faithful as required by EGNO's definition of a tensor functor. -/
theorem centerLift_isTensorFunctor_of_simpleUnit [Simple (𝟙_ P)] (nz : ¬ IsZero (𝟙_ C)) :
    letI := centerLiftBraided k C T
    letI : PreservesFiniteColimits (centerLift k C T) := (T.lift (centralPairBilinear k C)).property.1
    letI : (centerLift k C T).Additive := Functor.additive_of_preservesBinaryBiproducts _
    IsTensorFunctor k (centerLift k C T) := by
  let := centerLiftBraided k C T
  let : PreservesFiniteColimits (centerLift k C T) := (T.lift (centralPairBilinear k C)).property.1
  let : (centerLift k C T).Additive := Functor.additive_of_preservesBinaryBiproducts _
  let : (centerLift k C T).Linear k := (T.lift (centralPairBilinear k C)).property.2
  exact isTensorFunctor_of_rightExactMonoidal k _ (fun z => nz ((Center.forget C).map_isZero z))

/-- EGNO 8.6.1 with the full tensor-functor axioms for simple-unit tensor categories. -/
theorem centerLift_isTensorFunctor [RingCategory k C] [RingCategory k P] :
    letI := centerLiftBraided k C T
    letI : PreservesFiniteColimits (centerLift k C T) := (T.lift (centralPairBilinear k C)).property.1
    letI : (centerLift k C T).Additive := Functor.additive_of_preservesBinaryBiproducts _
    IsTensorFunctor k (centerLift k C T) := by
  let := RingCategory.simpleUnit (C := C) k
  let := RingCategory.simpleUnit (C := P) k
  exact centerLift_isTensorFunctor_of_simpleUnit k C T (fun z => id_nonzero _ (z.eq_zero_of_src _))

end CatLib.FusionCenter
