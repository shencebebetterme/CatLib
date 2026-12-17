/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 02:32:27 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.OppositeLinear
public import CatLib.FusionCategory.Equivalence

/-! # Fusion categories with reversed tensor product

The reverse tensor product is `X ⋆ Y = Y ⊗ X`. Its right dual of `X` is
the original left dual. The underlying linear category and simple classes
are equivalent to those of the original category.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalOpposite
variable {C : Type*} [Category* C]

/-- A pairing `(X,Y)` becomes the pairing `(Y,X)` for the reversed tensor. -/
@[instance_reducible] def reverseExactPairing [MonoidalCategory C] (X Y : C) [ExactPairing X Y] :
    ExactPairing (mop Y) (mop X) where
  coevaluation' := (η_ X Y).mop
  evaluation' := (ε_ X Y).mop
  coevaluation_evaluation' := Quiver.Hom.unmop_inj (ExactPairing.evaluation_coevaluation X Y)
  evaluation_coevaluation' := Quiver.Hom.unmop_inj (ExactPairing.coevaluation_evaluation X Y)

instance [MonoidalCategory C] [LeftRigidCategory C] : RightRigidCategory Cᴹᵒᵖ where
  rightDual X := { rightDual := mop (ᘁ X.unmop), exact := reverseExactPairing (ᘁ X.unmop) X.unmop }

instance [MonoidalCategory C] [RightRigidCategory C] : LeftRigidCategory Cᴹᵒᵖ where
  leftDual X := { leftDual := mop (X.unmopᘁ), exact := reverseExactPairing X.unmop (X.unmopᘁ) }

instance [MonoidalCategory C] [RigidCategory C] : RigidCategory Cᴹᵒᵖ where

variable (k : Type*) [Field k] (C) [FusionCategory k C]

/-- The reversed tensor product `X ⋆ Y = Y ⊗ X` on a fusion category is fusion over the same field. -/
@[instance_reducible] def FusionCategory.reverseTensor : FusionCategory k Cᴹᵒᵖ := by
  let e := unmopEquiv C
  let : e.functor.Additive := inferInstanceAs (unmopFunctor C).Additive
  let : e.functor.Linear k := inferInstanceAs ((unmopFunctor C).Linear k)
  letI : HasFiniteProducts Cᴹᵒᵖ := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  letI := abelianOfEquivalence e.functor
  have ss := isFiniteSemisimple_of_equivalence e (IsMultifusionCategory.semisimple (k := k) (C := C))
  letI : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  letI : Finite (SimpleClass Cᴹᵒᵖ) := Finite.of_equiv (SimpleClass C) (SimpleClass.equivOfEquivalence e).symm
  letI : LocallyFinite k Cᴹᵒᵖ := {
    hom_finite := fun _ _ => FiniteDimensional.of_injective (e.functor.mapLinearMap k) e.functor.map_injective
    finite_length := fun X => (ss X).hasFiniteLength }
  letI : IsMultitensorCategory k Cᴹᵒᵖ := {}
  let scalar := IsTensorCategory.unit_scalars (C := C) (k := k)
  letI := MultitensorCategory.ofExisting k Cᴹᵒᵖ
  apply FusionCategory.ofSemisimple k Cᴹᵒᵖ ss
  constructor
  · intro r s eq
    exact scalar.injective (End.ext (congrArg (fun f : End (𝟙_ Cᴹᵒᵖ) => f.asHom.unmop) eq))
  · intro f
    obtain ⟨r, hr⟩ := scalar.surjective (End.of f.asHom.unmop)
    exact ⟨r, End.ext (Quiver.Hom.unmop_inj (congrArg End.asHom hr))⟩

end CatLib
