/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:52:37 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.DeligneClassification
public import CatLib.HopfAlgebra.FiniteModuleRep.BraidedTwist
public import CatLib.HopfAlgebra.FiniteModuleRep.Ribbon
public import CatLib.HopfAlgebra.FiniteModuleRep.SemisimpleBlocks
public import CatLib.HopfAlgebra.SemisimpleFinite
public import CatLib.Models.FiniteGroupRepresentations.ParityBraiding

/-! # Semisimple triangular Hopf algebras in characteristic zero

EGNO 9.9.28. Reconstruct the symmetric category of modules as `Rep(G,z)`,
then compare the two (ordinary) fiber functors by the classification
of twists. The isomorphism identifies the universal R-matrix and, being
a bialgebra equivalence, also the antipode. Finiteness follows from
semisimplicity and surjectivity of the antipode.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FiniteModuleRep FiniteGroupRepresentations
open scoped TensorProduct MonoidAlgebra
set_option backward.isDefEq.respectTransparency false

universe w
variable {k : Type w} {H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    (q : QuasitriangularStructure k H)

/-- The double crossing acts by `R₂₁ R = 1` for a triangular Hopf algebra. -/
@[instance_reducible] def FiniteModuleRep.symmetricCategory (tri : q.IsTriangular) :
    SymmetricCategory (FiniteModuleRep k H) where
  toBraidedCategory := braidedCategory q
  symmetry X Y := by
    let := braidedCategory q
    apply FiniteModuleRep.hom_ext
    apply ModuleCat.hom_ext
    have h := doubleBraiding_hom q X Y
    rw [← show q.R⁻¹ = q.flipped from tri, inv_mul_cancel, Units.val_one, map_one] at h
    exact h

/-- EGNO Proposition 9.9.28. The distinguished element may be the identity.
The twisted triangular structure has coproduct `J⁻¹ Δ J` and R-matrix
`(J₂₁)⁻¹ R_z J`, with `R_z` given by `ParityR.formula`. -/
theorem QuasitriangularStructure.exists_groupAlgebra_twist [IsAlgClosed k] [CharZero k]
    [IsSemisimpleRing H] (tri : q.IsTriangular) :
    ∃ (G : Type w) (_ : Group G), Finite G ∧
      ∃ (z : G) (hz : ∀ g, g * z = z * g) (sq : z * z = 1) (J : BialgebraTwist k k[G]),
        letI := TwistedBy.hopfAlgebra J.property
        ∃ e : H ≃ₐc[k] TwistedBy J.val,
          TensorProduct.map e.toAlgEquiv.toLinearMap e.toAlgEquiv.toLinearMap q.R.val =
            ((parityStructure k z hz sq).twist J.property).R.val := by
  let := finite_of_semisimple (k := k) (H := H) q.antipode_bijective.2
  let := semisimpleFusion k H
  let := FiniteModuleRep.symmetricCategory q tri
  obtain ⟨G,i,fin,z,hz,sq,⟨E⟩⟩ := exists_super_rep_equivalence_over k (FiniteModuleRep k H)
  let : BraidedCategory (FDRep k G) := (Tannaka.representationSymmetry k z hz sq).toBraidedCategory
  let := braidedCategory (parityStructure k z hz sq)
  refine ⟨G,i,fin,z,hz,sq,?_⟩
  exact (parityStructure k z hz sq).exists_twist_of_braided q
    (E.trans (parityBraidedEquivalence k z hz sq)).symm

end CatLib
