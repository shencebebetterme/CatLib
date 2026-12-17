/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:38:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalSymmetryWeights
public import CatLib.FusionCategory.Dimension.CategoricalCentralizer
public import CatLib.FusionCategory.Sphericalization.BalancedDimensions

/-! # Equality of the dimensions of the two local subcategories (§11)

Lift both subcategories to their full preimages in the spherical cover.
The conjugation argument compares the sums of squared pivotal dimensions
there. Each supported simple downstairs contributes both signs upstairs. -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalChain
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

set_option synthInstance.maxSize 4096
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

open BalancedCover
open SphericalCover (fourthSquare signedSimpleEquiv signedRepIso uniform signScalar uniform_component)
open scoped CatLib.BalancedCover.Cover

section Cover
variable [Fintype (SimpleClass C)]

private theorem pivotal_iso {B : Type*} [Category* B] [FusionCategory ℂ B]
    (p : PivotalStructure B) {A D : B} (e : A ≅ D) :
    pivotalDimension ℂ p A = pivotalDimension ℂ p D :=
  congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := B)).symm (pivotalDimension_iso p e)

/-- The signed lifts of a label contribute equal squares. -/
private theorem signed_square (b : Bool) (i : SimpleClass C) :
    pivotalDimension ℂ (coverPivotal C)
      ((signedSimpleEquiv (comparison (C := C))) (b,i)).rep ^ 2 =
    squaredNormOfIso ℂ (simpleDoubleDualIso ℂ i) := by
  let j := comparison (C := C)
  have iso := pivotal_iso (coverPivotal C) (signedRepIso j b i)
  rw [iso,coverPivotal_dimension,uniform_component,
    squaredNormOfIso_independent ℂ (simpleDoubleDualIso ℂ i) (j.app i.rep),
    squaredNorm_of_balanced ℂ (balanced_simple i.rep)]
  change ((quantumDimensionLinear ℂ i.rep) (signScalar b • j.hom.app i.rep)) ^ 2 = _
  rw [map_smul]
  cases b <;> simp [signScalar,quantumDimensionLinear,j]

/-- Restrict doubling of the categorical dimension to any fusion subcategory,
using the full preimage in the cover. -/
theorem preimage_dimension [Fintype (SimpleClass (Cover C))] (S : ClosedSimpleClasses ℂ C) :
    ∑ i ∈ Finset.univ.filter (fun i : SimpleClass (Cover C) => S.property i.rep.obj),
      pivotalDimension ℂ (coverPivotal C) i.rep ^ 2 = 2 * S.categoricalDim := by
  let j := comparison (C := C)
  let e : Bool × SimpleClass C ≃ SimpleClass (Cover C) := signedSimpleEquiv j
  let F := SphericalCover.forget (fourthSquare j)
  have mem (b : Bool) (i : SimpleClass C) :
      S.property (e (b,i)).rep.obj ↔ S.mem i := by
    let a : (e (b,i)).rep.obj ≅ i.rep := F.mapIso (signedRepIso j b i)
    rw [← S.simple_rep]
    exact ⟨S.isTensor.of_iso a,S.isTensor.of_iso a.symm⟩
  have base : S.categoricalDim =
      ∑ i ∈ Finset.univ.filter S.mem, squaredNormOfIso ℂ (simpleDoubleDualIso ℂ i) := by
    rw [S.categoricalDim_eq_sum (simpleDoubleDualIso ℂ),Finset.sum_subtype _
      (by simp : ∀ i, i ∈ Finset.univ.filter S.mem ↔ S.mem i)]
  have row (b : Bool) (i : SimpleClass C) :
      pivotalDimension ℂ (coverPivotal C) (e (b,i)).rep ^ 2 =
      squaredNormOfIso ℂ (simpleDoubleDualIso ℂ i) := signed_square b i
  rw [base,Finset.sum_filter,Finset.sum_filter,← e.sum_comp,Fintype.sum_prod_type]
  simp [row,mem,two_mul]

private theorem local_cover_symmetry [Fintype (SimpleClass (Cover C))] (X : C) [Simple X] :
    2 * (localClasses X).categoricalDim = 2 * (localClasses (Xᘁ : C)).categoricalDim := by
  let F := SphericalCover.forget (fourthSquare (comparison (C := C)))
  let T : Cover C := ⟨X,lift C X⟩
  let p := coverPivotal C
  let := simple_rightDual ℂ X
  have h (Y : C) : (localClasses Y).property = localSubcategory Y :=
    Local.generated_property _
  have nz (A : Cover C) [Simple A.obj] : pivotalDimension ℂ p A ≠ 0 := by
    rw [show p = coverPivotal C by rfl,coverPivotal_dimension]
    exact simple_quantumDimension_ne_zero ℂ A.lift.1
  let : Simple T.obj := inferInstanceAs (Simple X)
  let : Simple (Tᘁ : Cover C).obj := inferInstanceAs (Simple (Xᘁ : C))
  rw [← preimage_dimension,← preimage_dimension,h,h]
  exact local_weight_symmetry F X T (fun _ => Iso.refl _) (fun _ => Iso.refl _)
    (pivotalDimension ℂ p) (pivotalDimension_sum_simples ℂ p) (pivotalDimension_tensor ℂ p)
    (pivotal_iso p) (mul_ne_zero (nz T) (nz (Tᘁ : Cover C)))

end Cover

/-- §11. The two local subcategories have equal intrinsic global dimensions
in any complex fusion category, without a pivotality assumption. -/
theorem local_categoricalDim_symmetry (X : C) [Simple X] :
    (localClasses X).categoricalDim = (localClasses (Xᘁ : C)).categoricalDim := by
  let := FiniteAbelianCategory.finite_simples (C := C) (k := ℂ)
  let := Fintype.ofFinite (SimpleClass C)
  let := FiniteAbelianCategory.finite_simples (C := Cover C) (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Cover C))
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) (local_cover_symmetry X)

/-- The two dimension symmetries of §11. -/
theorem local_dimension_symmetry [Fintype (SimpleClass C)] (X : C) [Simple X] :
    (localClasses X).fpDim = (localClasses (Xᘁ : C)).fpDim ∧
    (localClasses X).categoricalDim = (localClasses (Xᘁ : C)).categoricalDim :=
  ⟨local_fpDim_symmetry X,local_categoricalDim_symmetry X⟩

end CatLib.Frobenius.LocalChain
