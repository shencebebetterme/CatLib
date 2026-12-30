/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:26:07 +08:00
-/
module

public import CatLib.FusionCategory.Center.CanonicalStabilizer
public import CatLib.FusionCategory.Center.Subcategory
public import CatLib.FusionCategory.CondensableAction

/-! # The canonical Lagrangian algebra in the poset of connected étale algebras

For a fusion category with semisimple center the canonical algebra is
Lagrangian. Its orbit and stabilizer in the poset of connected étale
algebra classes are computed by the general results on finite tensor
categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory CondensableAlgebraClass BraidedAutEquivClass
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
attribute [local instance] centerRigid fusionOfCenter

variable (k : Type*) [Field k] [IsAlgClosed k]
  (C : Type*) [Category* C] [FusionCategory k C] [IsFusionCategory k (Center C)]

-- The center already carries its own preadditive and linear instances.
-- Use those instances when specializing the action on the poset.
@[instance_reducible] def centerCondensableAction : MulAction (BraidedAutEquivClass k (Center C))
    (CondensableAlgebraClass k (Center C)) :=
  instMulActionCondensableAlgebraClass (k := k) (C := Center C)

attribute [local instance] centerCondensableAction

/-- The canonical Lagrangian algebra as a point of the poset of
connected étale algebras in the center. -/
def canonicalCondensable : CondensableAlgebraClass k (Center C) :=
  CondensableAlgebraClass.of (canonicalAlgebra_lagrangian_of_isFusion k C).1

@[simp] theorem canonicalCondensable_toAlgebra :
    toAlgebra (canonicalCondensable k C) = CentralEnd.canonicalAlgebraClass k C :=
  (CentralEnd.canonicalAlgebraClass_eq k C (FusionCategory.centralInductionAdjunction k C)).symm

/-- Stabilizing the canonical Lagrangian algebra detects the full
induction subgroup. -/
theorem canonicalCondensable_stabilizer :
    (inductionHom k C).range =
      MulAction.stabilizer (BraidedAutEquivClass k (Center C)) (canonicalCondensable k C) := by
  refine Eq.trans ?_ (stabilizer_toAlgebra (canonicalCondensable k C))
  rw [canonicalCondensable_toAlgebra]
  exact CentralEnd.canonical_stabilizer k C

variable {k C} {B : Type*} [Category* B] [FusionCategory k B] [IsFusionCategory k (Center B)]
  (E : LinearBraidedEquivalence k (Center B) (Center C))

/-- An equivalence of centers descends to the base precisely when it
identifies the canonical points of the two posets. -/
theorem map_canonicalCondensable_iff :
    E.condensableClasses (canonicalCondensable k B) = canonicalCondensable k C ↔
      ∃ (P : B ⥤ C) (_ : P.Monoidal) (_ : P.IsEquivalence) (_ : P.Additive) (_ : P.Linear k),
        E.Isomorphic (linearMapEquivalence P) := by
  rw [← toAlgebra.injective.eq_iff, LinearBraidedEquivalence.toAlgebra_condensableClasses,
    canonicalCondensable_toAlgebra, canonicalCondensable_toAlgebra,
    CentralEnd.map_canonicalAlgebraClass_iff]

/-- Two fusion categories whose centers are identified with the same
braided fusion category are tensor equivalent exactly when their
transported canonical Lagrangian algebras lie in the same orbit. -/
theorem tensor_iff_common_condensable_orbit {A : Type*} [Category* A] [FusionCategory k A]
    [BraidedCategory A] (F : LinearBraidedEquivalence k (Center B) A)
    (G : LinearBraidedEquivalence k (Center C) A) :
    TensorCategory.IsTensorEquivalent k B C ↔
      G.condensableClasses (canonicalCondensable k C) ∈ MulAction.orbit (BraidedAutEquivClass k A)
        (F.condensableClasses (canonicalCondensable k B)) := by
  rw [← mem_orbit_toAlgebra, LinearBraidedEquivalence.toAlgebra_condensableClasses,
    LinearBraidedEquivalence.toAlgebra_condensableClasses, canonicalCondensable_toAlgebra,
    canonicalCondensable_toAlgebra, CentralEnd.tensor_iff_common_orbit F G]

end CatLib.FusionCenter
