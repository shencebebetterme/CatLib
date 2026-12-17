/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:24:32 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.CanonicalCover
public import CatLib.TensorCategory.Sphericalization.SquareMonoidal
public import CatLib.TensorCategory.Equivariantization.Abelian
public import CatLib.CategoryTheory.Linear.Transfer

/-! # The canonical sphericalization is an equivariantization (EGNO 9.3.4)

The double-dual comparison supplies the tensorators for the action of the
cyclic group of order two. The equivalence preserves the underlying objects
and morphisms and has identity unit and tensor comparisons on those carriers.
-/

@[expose] public section
noncomputable section
universe u
namespace CatLib.FusionCenter.CanonicalCover
open CategoryTheory MonoidalCategory SphericalCover
attribute [local instance] CategoricalGroupAction.trivial
set_option backward.isDefEq.respectTransparency false

variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [FusionCategory k C]
local notation "p" => Exists.choose (exists_balanced_comparison (C := C) k)
local notation "D" => Cover k C


/-- The canonical tensor action of the cyclic group of order two on the base
of the sphericalization, written using the balanced comparison. -/
@[instance_reducible] def tensorAction : TensorGroupAction k CoverGroup.{u} C :=
  squareTensorAction p (canonicalFourthDual_tensor k) ⟨doubleDualUnit, (canonicalFourthDual_unit k).symm⟩ rfl k

/-- The canonical cover of any fusion category over an algebraically closed field
is equivalent to the category of equivariant objects for the cyclic action. -/
def equivariantizationEquivalence : D ≌ EquivariantObject CoverGroup.{u} C := squareEquivalence p

/-- The correspondence is compatible with tensor products on both sides. -/
@[instance_reducible] def equivariantizationMonoidal :
    letI := monoidal (C := C) k
    letI := tensorAction k C
    (equivariantizationEquivalence k C).functor.Monoidal :=
  squareFunctorMonoidal p (canonicalFourthDual_tensor k) ⟨doubleDualUnit, (canonicalFourthDual_unit k).symm⟩ rfl

/-- Forgetting an equivariant structure recovers the original underlying object. -/
def equivariantizationForgetIso : (equivariantizationEquivalence k C).functor ⋙ EquivariantObject.forget CoverGroup.{u} C ≅
    SphericalCover.forget (canonicalFourthDual (C := C) k) := squareForgetIso p

/-- Hom groups of normalized lifts are obtained from equivariant intertwiners. -/
@[instance_reducible] def preadditive : Preadditive D :=
  Preadditive.ofFullyFaithful (equivariantizationEquivalence k C).fullyFaithfulFunctor

/-- The scalar action on intertwiners gives the linear structure over the original field. -/
@[instance_reducible] def linear :
    letI := preadditive k C
    Linear k D := by
  letI := tensorAction k C
  letI := preadditive k C
  let e := equivariantizationEquivalence k C
  letI := e.fullyFaithfulFunctor.additive_ofFullyFaithful
  exact linearOfFullyFaithful k e.functor e.fullyFaithfulFunctor

/-- The equivalence identifying sphericalization with equivariantization is linear. -/
theorem equivariantizationLinear :
    letI := tensorAction k C
    letI := preadditive k C
    letI := linear k C
    (equivariantizationEquivalence k C).functor.Linear k := by
  let := tensorAction k C
  let := preadditive k C
  let e := equivariantizationEquivalence k C
  let := e.fullyFaithfulFunctor.additive_ofFullyFaithful
  exact linearFunctor_ofFullyFaithful k e.functor e.fullyFaithfulFunctor

end CatLib.FusionCenter.CanonicalCover
