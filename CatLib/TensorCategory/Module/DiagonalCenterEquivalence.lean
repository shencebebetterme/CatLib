/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:28:47 +08:00
-/
module

public import CatLib.TensorCategory.Module.DualTensorIdeals
public import CatLib.TensorCategory.Module.ExactCenterMorita
public import CatLib.TensorCategory.Module.MoritaReverse
public import CatLib.TensorCategory.Module.BlockMorita
public import CatLib.TensorCategory.Module.DualCenterBraiding

/-! # Centers of diagonal blocks of module duals

The reversed dual has the same center as the acting category, and its
unit summands give faithful columns. This compares the original category
with each diagonal component, without a choice of an indecomposable
summand of the module category.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open scoped MonoidalLeftAction CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v w
variable (k : Type*) [Field k] [IsAlgClosed k]

namespace BlockMorita
variable {D : Type u} [Category.{v} D] [FiniteMultitensorCategory k D]
    {U : D} [Simple U] (p : Retract U (𝟙_ D))

/-- The column at a unit summand compares the center of an
indecomposable multitensor category to the center of that diagonal. -/
def diagonalCenterEquivalence (hc : IsIndecomposableMultitensorCategory D) :
    letI := blockFiniteTensor k p
    letI : MonoidalPreadditive (Block p p) := (blockFiniteTensor k p).monoidalPreadditive
    LinearBraidedEquivalence k (Center D) (Center (Block p p)) := by
  let := blockFiniteTensor k p
  let : MonoidalPreadditive (Block p p) := (blockFiniteTensor k p).monoidalPreadditive
  let := columnLinear k p
  let := diagonalEquivalenceLinear k p
  let := diagonalEquivalenceMonoidal k p
  let e := MoritaDualEquivalence.ofReverse k (diagonalEquivalence k p)
  exact e.braidedCenterEquivalenceOfFaithful (column_faithful k p hc)

end BlockMorita

namespace DualModuleCategory
open BlockMorita
variable {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k] (exactM : IsExactModuleAction C M)

local notation "D" => DualModuleCategory C M k
local notation "R" => (DualModuleCategory C M k)ᴹᵒᵖ

/-- Every diagonal block of the reversed dual of a nonzero finite exact
module category has the same braided center as the original category. -/
def diagonalCenterEquivalence (nz : ∃ m : M, ¬ IsZero m) {U : R} [Simple U]
    (p : Retract U (𝟙_ R)) :
    letI := reverseFiniteMultitensorOfExact k exactM
    letI := blockFiniteTensor k p
    letI : MonoidalPreadditive (Block p p) := (blockFiniteTensor k p).monoidalPreadditive
    LinearBraidedEquivalence k (Center C) (Center (Block p p)) := by
  let := reverseFiniteMultitensorOfExact k exactM
  let := blockFiniteTensor k p
  let : MonoidalPreadditive (Block p p) := (blockFiniteTensor k p).monoidalPreadditive
  let : (CategoryTheory.Equivalence.refl : R ≌ R).functor.Linear k := ⟨fun _ _ => rfl⟩
  let e := MoritaDualEquivalence.ofReverse (C := C) (M := M) k
    (CategoryTheory.Equivalence.refl : R ≌ R)
  let a := e.braidedCenterEquivalenceOfFaithful (faithful_of_nonzero k nz)
  let b := BlockMorita.diagonalCenterEquivalence k p (reverse_indecomposable k exactM)
  exact a.trans b

/-- A convenient proposition form for classification by centers. -/
theorem diagonal_equivalentCenters (nz : ∃ m : M, ¬ IsZero m) {U : R} [Simple U]
    (p : Retract U (𝟙_ R)) :
    letI := reverseFiniteMultitensorOfExact k exactM
    letI := blockFiniteTensor k p
    letI : MonoidalPreadditive (Block p p) := (blockFiniteTensor k p).monoidalPreadditive
    HaveEquivalentCenters k C (Block p p) := by
  let := reverseFiniteMultitensorOfExact k exactM
  let := blockFiniteTensor k p
  let : MonoidalPreadditive (Block p p) := (blockFiniteTensor k p).monoidalPreadditive
  let E := diagonalCenterEquivalence k exactM nz p
  refine ⟨E.equiv, ⟨E.braided⟩, ?_⟩
  intro X Y a f g t eq
  have ht : t = a • f + g := Center.ext _ _ eq
  rw [ht, E.equiv.functor.map_add, E.equiv.functor.map_smul]
  rfl

omit [IsAlgClosed k] in
include exactM in
/-- If M is nonzero then the identity functor, the unit of the reversed
dual, is a nonzero object. -/
theorem reverse_unit_nonzero (nz : ∃ m : M, ¬ IsZero m) : ¬ IsZero (𝟙_ R) := by
  let := finiteMultitensorOfExact k exactM
  let := linearModuleCategory k exactM
  obtain ⟨m,hm⟩ := nz
  intro z
  apply hm
  exact (actionRight D m).map_isZero ((unmopFunctor D).map_isZero z)

end DualModuleCategory
end CatLib
