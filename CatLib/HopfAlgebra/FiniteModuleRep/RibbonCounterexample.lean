/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:28:02 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.InvisibleInvolution
public import CatLib.HopfAlgebra.FiniteModuleRep.RibbonIsomorphism
public import CatLib.HopfAlgebra.Functions.Monoid

/-! # A counterexample to unrestricted recovery in EGNO 8.11.2

Take H = k[G] with R = 1 and the central involution z of
`InvisibleInvolution`. Both 1 and z are ribbon elements. No algebra
automorphism can send 1 to z, yet the two twists are literally equal on
the finite-dimensional representations. This rules out injectivity even
after passing to any equivalence relation on the categorical side.
-/

@[expose] public section
noncomputable section
namespace CatLib.InvisibleInvolution
open CategoryTheory MonoidalCategory FiniteModuleRep QuasitriangularStructure
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k]

local notation "H" => MonoidAlgebra k G
local notation "j" => MonoidAlgebra.of k G

theorem z_scalar_ne_one : (j) z ≠ 1 := by
  intro h
  exact z_ne_one (MonoidAlgebra.of_injective (R := k) (h.trans (map_one (j)).symm))

/-- Every finite-dimensional module sees z as the identity. -/
theorem z_action (X : FiniteModuleRep k H) : X.ρ ((j) z) = 1 :=
  invisible k (X.ρ.toMonoidHom.comp (j))

theorem infinite_dimensional : ¬FiniteDimensional k H := by
  intro h
  apply z_scalar_ne_one k
  exact action_ext k H fun X => (z_action k X).trans (map_one X.ρ).symm

/-- The central bit flip commutes with every element of the group algebra. -/
theorem z_central (a : H) : Commute ((j) z) a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => exact Commute.zero_right _
  | add a b ha hb => exact ha.add_right hb
  | single g c =>
    rw [MonoidAlgebra.single_eq_algebraMap_mul_of]
    refine Commute.mul_right (Algebra.commutes c ((j) z)).symm ?_
    exact (show Commute z g from central g).map (j)

theorem z_square : (j) z * (j) z = 1 := by rw [← map_mul, z_mul_z, map_one]

/-- The symmetric group-algebra braiding. -/
def triangular : QuasitriangularStructure k H :=
  ofCocommutative (FiniteFunctions.monoidAlgebra_antipode_involutive k).bijective

def trivialRibbon : (triangular k).RibbonElement :=
  (triangular k).ribbonOne (ofCocommutative_isTriangular _)

def hiddenRibbon : (triangular k).RibbonElement where
  v := ⟨(j) z, (j) z, z_square k, z_square k⟩
  central := z_central k
  comul_eq := by
    have ht : (triangular k).flipped * (triangular k).R = 1 := by
      rw [← show (triangular k).IsTriangular from ofCocommutative_isTriangular _,
        inv_mul_cancel]
    rw [ht, inv_one, Units.val_one, mul_one]
    exact (MonoidAlgebra.isGroupLikeElem_of (R := k) (A := k) z).comul_eq_tmul_self
  antipode_eq := by
    change HopfAlgebra.antipode k ((j) z) = (j) z
    rw [FiniteFunctions.monoidAlgebra_antipode_of, inv_eq_of_mul_eq_one_right z_mul_z]

theorem not_isomorphic :
    ¬(triangular k).RibbonIsomorphic (trivialRibbon k) (hiddenRibbon k) := by
  rintro ⟨e, _, he⟩
  change e 1 = (j) z at he
  exact z_scalar_ne_one k (he.symm.trans (map_one e))

theorem twists_equal :
    (trivialRibbon k).toRibbonStructure = (hiddenRibbon k).toRibbonStructure := by
  let := braidedCategory (triangular k)
  let := rigidCategory (triangular k).antipode_bijective
  apply RibbonStructure.ext_twist
  apply Iso.ext
  ext X : 2
  apply hom_ext
  apply ModuleCat.hom_ext
  change X.ρ 1 = X.ρ ((j) z)
  rw [map_one, z_action]

/-- Two distinct isomorphism classes give the same categorical ribbon structure. -/
theorem distinct_classes_same_twist :
    (Quotient.mk (triangular k).ribbonSetoid (trivialRibbon k) ≠
      Quotient.mk (triangular k).ribbonSetoid (hiddenRibbon k)) ∧
    (trivialRibbon k).toRibbonStructure = (hiddenRibbon k).toRibbonStructure :=
  ⟨fun h => not_isomorphic k (Quotient.exact h), twists_equal k⟩

end CatLib.InvisibleInvolution
