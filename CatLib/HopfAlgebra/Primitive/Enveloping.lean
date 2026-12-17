/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:56:16 +08:00
-/
module

public import CatLib.HopfAlgebra.Primitive.Generators
public import CatLib.HopfAlgebra.EnvelopingPBW

/-! # Primitives of the universal enveloping algebra (EGNO 5.5.4(ii))

Modulo words of lower degree, all permutations in the symmetrization of
a product agree. Thus the top term obeys the same diagonal polynomial
identity as in the symmetric algebra. This argument identifies the image
of the generators without assuming the PBW theorem.
-/

@[expose] public section
namespace UniversalEnvelopingAlgebra
open Bialgebra Coalgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable (k L : Type*) [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]

/-- The primitive elements are exactly the images of the Lie generators. -/
theorem isPrimitiveElem_iff (p : UniversalEnvelopingAlgebra k L) :
    IsPrimitiveElem k p ↔ ∃ x : L, ι k x = p := by
  refine CatLib.Primitive.isPrimitiveElem_iff_mem (L := (ι k (L := L)).toLinearMap.range)
    ?_ ?_ (adjoin_range_ι k L) p
  · rintro _ ⟨x, rfl⟩
    exact isPrimitiveElem_ι k x
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨⁅x, y⁆, (ι k (L := L)).map_lie x y⟩

theorem primitive_eq_range :
    skewPrimitive k (1 : UniversalEnvelopingAlgebra k L) 1 =
      (ι k (L := L)).toLinearMap.range :=
  Submodule.ext fun p => isPrimitiveElem_iff k L p

/-- The Lie generators identify the original vector space with the whole
primitive subspace. The injection uses only the degree-one part of PBW. -/
noncomputable def primitiveEquiv :
    L ≃ₗ[k] skewPrimitive k (1 : UniversalEnvelopingAlgebra k L) 1 :=
  LinearEquiv.ofBijective ((ι k (L := L)).toLinearMap.codRestrict _ (isPrimitiveElem_ι k))
    ⟨fun _ _ h => ι_injective k L (congrArg Subtype.val h), fun p => by
      obtain ⟨x, hx⟩ := (isPrimitiveElem_iff k L p).mp p.property
      exact ⟨x, Subtype.ext hx⟩⟩

@[simp] theorem primitiveEquiv_apply (x : L) :
    (primitiveEquiv k L x).val = ι k x := rfl

theorem primitiveEquiv_lie (x y : L) :
    (primitiveEquiv k L ⁅x, y⁆).val =
      (primitiveEquiv k L x).val * (primitiveEquiv k L y).val -
      (primitiveEquiv k L y).val * (primitiveEquiv k L x).val :=
  (ι k (L := L)).map_lie x y

end UniversalEnvelopingAlgebra
