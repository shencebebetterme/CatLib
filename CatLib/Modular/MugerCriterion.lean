module

public import CatLib.Modular.MugerNondegeneracy
public import CatLib.FusionCategory.Center.BraidedPairS
public import CatLib.FusionCategory.Center.SphericalModularity
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # The Müger criterion for a complex ribbon fusion category

The spherical center has nonsingular S-matrix. If the Müger center of the
original category is trivial, its positive and reverse braided sections
enumerate all central simples. In that basis the center matrix is the
Kronecker product of the original matrix and its complex conjugate.
See EGNO, Theorem 8.20.7.
-/

@[expose] public section
noncomputable section
open CategoryTheory Matrix MonoidalCategory
open scoped Classical Kronecker ComplexConjugate
namespace CatLib
open FusionCenter
attribute [local instance] centerRigid CategoryTheory.Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]

/-- A complex ribbon fusion category has invertible categorical S-matrix
exactly when its transparent objects are the finite sums of the tensor unit. -/
theorem RibbonStructure.isModular_iff_isMugerNondegenerate (r : RibbonStructure C) :
    r.IsModular ℂ ↔ IsMugerNondegenerate C := by
  refine ⟨r.isMugerNondegenerate_of_isModular ℂ, fun nd => ?_⟩
  let := fusionCategory_center ℂ C
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := Center C)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let p := r.toBraidingTwist.toPivotal
  let u := ribbonCenterOfSpherical ℂ p r.isSpherical
  have hu : CenterTwistInducedBy p u.toBraidingTwist := centerBraidingTwist_induced p
  let e := Nondegenerate.braidedPairEquiv p r.isSpherical nd u hu
  let A := r.sMatrix ℂ
  have matrix : (u.sMatrix ℂ).submatrix e e = A ⊗ₖ A.map conj := by
    ext ⟨i,j⟩ ⟨k,l⟩
    exact braidedPair_sMatrix_of_equiv p r (fun _ => rfl) u hu e
      (Nondegenerate.braidedPairLabelRepIso nd) (Nondegenerate.braidedPairLabel_fusion nd) i j k l
  have nz : (u.sMatrix ℂ).det ≠ 0 := centerRibbon_isModular p r.isSpherical
  rw [← Matrix.det_submatrix_equiv_self e, matrix, Matrix.det_kronecker] at nz
  change A.det ≠ 0
  let : Nonempty (SimpleClass C) := ⟨fusionUnitClass ℂ⟩
  intro zero
  exact nz (by rw [zero, zero_pow Fintype.card_ne_zero, zero_mul])

end CatLib
