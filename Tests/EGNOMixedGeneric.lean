/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:00:01 +08:00
-/
import CatLib.TensorCategory.Tannaka.MixedGeneric

noncomputable section
open CategoryTheory MonoidalCategory Limits CatLib CatLib.Tannaka
open MatrixCoefficient
open scoped MatrixCoefficient.Mixed

universe u v
variable (k : Type v) [Field k] [IsAlgClosed k] {K : Type u} [Field K]
    [Algebra k K] [NeZero (2 : K)]
    {A : Type*} [Category* A] [Abelian A] [MonoidalCategory A] [BraidedCategory A]
    [Linear k A] [LocallyFinite k A] [Simple (𝟙_ A)] [EssentiallySmall.{u} A]

example (F G : A ⥤ ModuleCat.{u} K) [F.Monoidal] [G.Monoidal]
    [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
    [HasColimit (mixedDual F G)] [PreservesFiniteLimits F] [PreservesFiniteColimits G]
    {z : TensorAut F} {t : TensorAut G} (hF : IsSuperFiberFunctorOver k F z)
    (hG : IsSuperFiberFunctorOver k G t) :
    ∃ (Ω : Type u) (_ : Field Ω) (χ : Mixed F G →+* Ω),
      Function.Injective (χ.comp (Mixed.scalarPair F G k)) :=
  Mixed.generic_character F G k hF hG

#print axioms Affine.tensor_expansion
#print axioms Affine.specializeRight_ne_zero
#print axioms Affine.tensor_isDomain
#print axioms epi_of_independent_projections
#print axioms epi_of_independent_coords
#print axioms mixedCoeff_add
#print axioms Mixed.source
#print axioms Mixed.source_ground
#print axioms Mixed.commute_source
#print axioms Mixed.source_independent
#print axioms Mixed.exchange_over
#print axioms Mixed.signedOver
#print axioms Mixed.character_preserving
#print axioms Mixed.scalarPair
#print axioms Mixed.scalarPair_injective
#print axioms Mixed.generic_character
