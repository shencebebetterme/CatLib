/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:12:19 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.BraidedAlgebra.Opposite
public import CatLib.TwoCategory.TwoVect.BraidedAlgebra.Crossing

/-! # Braided algebras in 2Vect

The crossing is an invertible 2-cell between multiplication and the
opposite multiplication on the whole Deligne square. Naturality is
automatic. The two hexagon identities are imposed on triples of pure
tensors. Restriction and Deligne extension are inverse on the entire
type of braidings.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]

namespace AlgebraObject
variable (A : AlgebraObject k)

/-- Postcomposition with an isomorphism identifies the two types of
isomorphisms with fixed source. -/
def postcompose {C : Type*} [Category* C] {x y z : C} (e : y ≅ z) :
    (x ≅ y) ≃ (x ≅ z) where
  toFun f := f ≪≫ e
  invFun f := f ≪≫ e.symm
  left_inv f := Iso.ext (by simp)
  right_inv f := Iso.ext (by simp)

/-- Restrict a 2-cell `μ ≅ μᵒᵖ` to exterior pairs, then use the comparison
`μᵒᵖ(x ⊠ y) ≅ μ(y ⊠ x)`. Full faithfulness gives the inverse operation. -/
def crossingEquiv :
    (A.algebra.mul ≅ A.opposite.algebra.mul) ≃ Crossing A.toMonoidal.base.carrier := by
  let E := tensorHomEquivalence A.base A.base A.base
  let P := rightExactBilinear k A.base.carrier A.base.carrier A.base.carrier
  let Q : (A.algebra.mul ≅ A.opposite.algebra.mul) ≃
      ((onPairs A.algebra.mul).obj ≅ (onPairs A.opposite.algebra.mul).obj) :=
    E.fullyFaithfulFunctor.isoEquiv.trans P.fullyFaithfulι.isoEquiv
  exact Q.trans (postcompose A.oppositeMulIso)

/-- A braiding is an invertible 2-cell on the Deligne square satisfying
the two hexagons on triples `(x,y,z)`. -/
def Braiding := {c : A.algebra.mul ≅ A.opposite.algebra.mul //
  Crossing.Hexagons (A.crossingEquiv c)}

/-- The classification is an equivalence of the choices of braiding,
not only a test of their existence. -/
def braidingEquiv : A.Braiding ≃ BraidedCategory A.toMonoidal.base.carrier :=
  (A.crossingEquiv.subtypeEquiv (p := fun c => Crossing.Hexagons (A.crossingEquiv c))
    (q := Crossing.Hexagons) (fun _ => Iff.rfl)).trans (Crossing.equiv _)

end AlgebraObject

namespace LinearMonoidal
variable (M : LinearMonoidal k)

/-- A braiding on the original category transports across the round-trip
monoidal comparison and extends to the Deligne square. -/
def algebraBraiding [BraidedCategory M.base.carrier] : M.toAlgebra.Braiding :=
  M.toAlgebra.braidingEquiv.symm
    (BraidedCategory.ofFullyFaithful M.roundTrip.equiv.functor)

/-- Existence of a braiding is preserved and reflected by Deligne extension. -/
theorem braiding_iff :
    Nonempty M.toAlgebra.Braiding ↔ Nonempty (BraidedCategory M.base.carrier) := by
  constructor
  · rintro ⟨b⟩
    let := M.toAlgebra.braidingEquiv b
    exact ⟨BraidedCategory.ofFullyFaithful M.roundTrip.symm.equiv.functor⟩
  · rintro ⟨b⟩
    exact ⟨M.algebraBraiding⟩

end LinearMonoidal

/-- In particular, a braided multifusion category supplies a braided
algebra in 2Vect. This applies without a simplicity condition on the unit. -/
def AlgebraObject.ofMultifusionBraiding (k : Type u) [Field k] [IsAlgClosed k]
    (C : Type (u+1)) [Category.{u} C] [MultifusionCategory k C] [BraidedCategory C] :
    (AlgebraObject.ofMultifusion k C).Braiding := by
  letI : BraidedCategory (LinearMonoidal.ofMultifusion k C).base.carrier :=
    inferInstanceAs (BraidedCategory C)
  exact (LinearMonoidal.ofMultifusion k C).algebraBraiding

end CatLib.TwoCategory.TwoVect
