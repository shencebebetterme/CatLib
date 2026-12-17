/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:27:41 +08:00
-/
module

public import CatLib.TensorCategory.Center.DeligneExterior
public import CatLib.TensorCategory.Center.BraidedDeligneFunctor

/-! # The comparison from the Deligne product of centers (EGNO 8.6.3)

Use separate right exactness of the exterior functor on central objects
and the Deligne universal property to obtain the comparison
`Z(C) ⊠ Z(D) ⥤ Z(C ⊠ D)`. Its strong monoidal and braided structures are
determined on exterior objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct

open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
attribute [local instance] productBraiding centerRigid Abelian.hasFiniteBiproducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts

universe u v
variable {k : Type*} [Field k]
    {C D : Type*} [Category* C] [Category* D] [MultitensorCategory k C] [MultitensorCategory k D]
    {P : Type u} [Category.{v} P] [MultitensorCategory k P]
    (T : DeligneTensorProduct.{v,u} k C D P) [T.tensor.obj.Monoidal]

local notation "J" => T.tensor.obj

/-- The central exterior product is separately right exact and linear.
Forgetting its crossings reduces this to the original exterior product. -/
def centerExteriorBilinear : RightExactBilinearFunctor k (Center C) (Center D) (Center P) := by
  refine ⟨T.centerExterior, ?_, ?_⟩
  · intro Y
    let F := Prod.sectL (Center C) Y ⋙ T.centerExterior
    let G := Prod.sectL C Y.1 ⋙ (J)
    have : PreservesFiniteColimits G := (T.tensor.property.1 Y.1).1
    have : G.Linear k := (T.tensor.property.1 Y.1).2
    have : PreservesFiniteColimits (F ⋙ Center.forget P) :=
      inferInstanceAs (PreservesFiniteColimits (Center.forget C ⋙ G))
    refine ⟨preservesFiniteColimits_of_reflects_of_preserves F (Center.forget P), ?_⟩
    exact ⟨fun {X Z f} r ↦ Center.ext _ _ (G.map_smul r f.f)⟩
  · intro X
    let F := Prod.sectR X (Center D) ⋙ T.centerExterior
    let G := Prod.sectR X.1 D ⋙ (J)
    have : PreservesFiniteColimits G := (T.tensor.property.2 X.1).1
    have : G.Linear k := (T.tensor.property.2 X.1).2
    have : PreservesFiniteColimits (F ⋙ Center.forget P) :=
      inferInstanceAs (PreservesFiniteColimits (Center.forget D ⋙ G))
    refine ⟨preservesFiniteColimits_of_reflects_of_preserves F (Center.forget P), ?_⟩
    exact ⟨fun {Y Z f} r ↦ Center.ext _ _ (G.map_smul r f.f)⟩

variable {Q : Type*} [Category* Q] [MultitensorCategory k Q]
    (S : DeligneTensorProduct.{v,max u v} k (Center C) (Center D) Q)

/-- The canonical linear comparison from the product of the centers. -/
abbrev centerComparison : Q ⥤ Center P := (S.lift T.centerExteriorBilinear).obj

instance centerComparison_linear : (T.centerComparison S).Linear k :=
  (S.lift T.centerExteriorBilinear).property.2

instance centerComparison_rex : PreservesFiniteColimits (T.centerComparison S) :=
  (S.lift T.centerExteriorBilinear).property.1

instance centerComparison_additive : (T.centerComparison S).Additive :=
  Functor.additive_of_preservesBinaryBiproducts _

/-- Restriction of the comparison is the specified central exterior product. -/
def centerComparisonIso : S.tensor.obj ⋙ T.centerComparison S ≅ T.centerExterior :=
  S.liftIso T.centerExteriorBilinear

section Monoidal
variable [S.tensor.obj.Monoidal]

instance centerComparison_monoidal : (T.centerComparison S).Monoidal :=
  S.monoidalOfExterior _ T.centerExterior (T.centerComparisonIso S)

theorem centerComparisonIso_isMonoidal : (T.centerComparisonIso S).hom.IsMonoidal :=
  S.monoidalOfExterior_isMonoidal _ T.centerExterior (T.centerComparisonIso S)

/-- For simple units the comparison is an exact faithful tensor functor. -/
theorem centerComparison_isTensorFunctor [RingCategory k P] [RingCategory k Q] :
    IsTensorFunctor k (T.centerComparison S) := by
  have := RingCategory.simpleUnit (C := Q) k
  have := RingCategory.simpleUnit (C := P) k
  exact isTensorFunctor_of_rightExactMonoidal k _ (fun z ↦
    id_nonzero (𝟙_ P) (((Center.forget P).map_isZero z).eq_zero_of_src _))

end Monoidal

/-- If the Deligne presentation of the source carries the componentwise
braiding then the comparison preserves it. -/
@[instance_reducible] def centerComparisonBraided [BraidedCategory Q] [S.tensor.obj.Braided] :
    (T.centerComparison S).Braided :=
  S.braidedOfExterior _ T.centerExterior (T.centerComparisonIso S)
    (Functor.LaxBraided.braided (F := S.tensor.obj))
    (Functor.LaxBraided.braided (F := T.centerExterior))

end CatLib.DeligneTensorProduct
