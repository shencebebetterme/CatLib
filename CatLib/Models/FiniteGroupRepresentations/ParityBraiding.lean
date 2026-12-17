/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:51:55 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.ParityR
public import CatLib.HopfAlgebra.FiniteModuleRep.Braided
public import CatLib.HopfAlgebra.Functions.Monoid
public import CatLib.Models.FiniteGroupRepresentations.GroupAlgebra
public import CatLib.TensorCategory.Tannaka.Super

/-! # The representation category of the parity R-matrix

For a central involution `z`, the symmetry of `Rep(G,z)` is the braiding
of the group algebra with EGNO's parity R-matrix. The tensor equivalence
extends the group action linearly, without changing the vector spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory Functor.LaxMonoidal FiniteModuleRep Tannaka
open scoped MonoidAlgebra TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] [NeZero (2 : k)] {G : Type w} [Group G]
    (z : G) (hz : ∀ g, g * z = z * g) (sq : z * z = 1)
local notation "j" => MonoidAlgebra.of k G

include hz in
omit [NeZero (2 : k)] in
/-- The distinguished group element is central in the group algebra. -/
theorem parity_central (a : k[G]) : Commute ((j) z) a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => exact Commute.zero_right _
  | add a b ha hb => exact ha.add_right hb
  | single g c =>
    rw [MonoidAlgebra.single_eq_algebraMap_mul_of]
    refine Commute.mul_right (Algebra.commutes c ((j) z)).symm ?_
    exact (show Commute z g from (hz g).symm).map (j)

/-- The triangular structure associated with `z`, allowing also `z = 1`. -/
def parityStructure (hz : ∀ g, g * z = z * g) (sq : z * z = 1) :
    QuasitriangularStructure k k[G] :=
  ParityR.structureOfParity k ((j) z) (by rw [← map_mul, sq, map_one])
    (MonoidAlgebra.isGroupLikeElem_of (R := k) (A := k) z) (parity_central k z hz)
    (FiniteFunctions.monoidAlgebra_antipode_involutive k).bijective

theorem parityStructure_triangular : (parityStructure k z hz sq).IsTriangular :=
  ParityR.isTriangular _ _ _ _ _ _

local notation "L" => groupAlgebraFunctor k G
local notation "Rz" => parityStructure k z hz sq

/-- The R-matrix acts by the Koszul sign before the ordinary interchange. -/
theorem parityStructure_action (X Y : FDRep k G) :
    ((L).obj X).tensorAction ((L).obj Y) (Rz).R.val =
      (Parity.sign k (Action.ρ X z).asHom.hom (Action.ρ Y z).asHom.hom).hom := by
  change ((L).obj X).tensorAction ((L).obj Y) (ParityR.matrix k (MonoidAlgebra.single z 1)) = _
  rw [ParityR.matrix, map_add, tensorAction_tmul, tensorAction_tmul, ParityR.even,
    ParityR.odd, map_smul, map_smul, map_add, map_sub, map_one, map_one,
    groupAlgebra_single, groupAlgebra_single]
  rfl

/-- The usual group-algebra equivalence respects the parity braiding. -/
def parityBraidedEquivalence :
    letI : BraidedCategory (FDRep k G) := (representationSymmetry k z hz sq).toBraidedCategory
    letI := braidedCategory (Rz)
    LinearBraidedEquivalence k (FDRep k G) (FiniteModuleRep k k[G]) := by
  letI : BraidedCategory (FDRep k G) := (representationSymmetry k z hz sq).toBraidedCategory
  letI := braidedCategory (Rz)
  let : (L).Additive := Functor.additive_of_preserves_binary_products _
  let : (L).Braided := {
    toMonoidal := groupAlgebraFunctor_monoidal k G
    braided := fun X Y => by
      apply FiniteModuleRep.hom_ext
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun t => ?_
      exact congrArg (TensorProduct.comm k X Y)
        (LinearMap.congr_fun (parityStructure_action k z hz sq X Y).symm t) }
  exact { equiv := (L).asEquivalence
          braided := inferInstanceAs (L).Braided
          additive := inferInstanceAs (L).Additive
          linear := inferInstanceAs ((L).Linear k) }

end CatLib.FiniteGroupRepresentations
