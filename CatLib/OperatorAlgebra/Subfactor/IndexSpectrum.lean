/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:33:17 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.FiniteDepth
public import CatLib.FusionCategory.Frobenius.IndexSpectrum

/-! # Jones' discrete index values at finite depth

The free-module and forgetful functors give a rectangular matrix
whose Gram matrix acts on even dimensions by the Jones index.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FiniteDepth
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

/-- The internal endomorphism dimension of a nonzero object of a
semisimple module category belongs to the index spectrum. -/
theorem PrincipalGraph.indexSpectrum (k : Type) [Field k] [IsAlgClosed k]
    {C M : Type*} [Category.{0} C] [FusionCategory k C] [Category.{0} M]
    [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    [Fintype (SimpleClass M)] (m : M) (ss : ∀ Y : M, IsFiniteSemisimple Y)
    (pos : 0 < fusionFPDim k (canonical k C m)) :
    Frobenius.IndexSpectrum (fusionFPDim k (canonical k C m)) := by
  let := SimpleClass.fintype k C
  let : Nonempty (SimpleClass C) := ⟨fusionUnitClass k⟩
  let a : Matrix (SimpleClass C) (SimpleClass M) ℤ := Matrix.of fun i j => edges k m i j
  refine Frobenius.IndexSpectrum.of_gram a (fun _ _ => Int.natCast_nonneg _) pos
    (fun i => fusionFPDim_rep_pos k i) ?_
  ext i
  simp only [a, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
    Int.coe_castRingHom, Matrix.of_apply, Int.cast_natCast, Pi.smul_apply, smul_eq_mul]
  simp_rw [odd_sum k m]
  exact (even_sum k m ss i).trans (mul_comm ..)

theorem FiniteDepth.indexSpectrum {C : Type*} [Category.{0} C] [FusionCategory ℂ C]
    (X : C) [MonObj X] (sep : IsSeparableAlgebraObject X) (pos : 0 < fusionFPDim ℂ X) :
    Frobenius.IndexSpectrum (fusionFPDim ℂ X) := by
  let := RightModules.finiteAbelian_of_separable ℂ X sep
  let := SimpleClass.fintype ℂ (RightModules X)
  rw [← canonical_regular ℂ X] at pos ⊢
  exact PrincipalGraph.indexSpectrum ℂ (C:=C) (RightModules.regular X)
    (RightModules.semisimple_of_fusion ℂ sep) pos

namespace Subfactor.Embedding.Amplification
variable {N M : Type} [CStarAlgebra N] [CStarAlgebra M] {F : Standard N} {G : Standard M}
    {S : Embedding F G} (A : Amplification S) (h : S.HasFiniteDepth)
include h

theorem indexSpectrum : Frobenius.IndexSpectrum A.jonesIndex := by
  let := (A.even h).toSystem.schur.abelian
  let := (A.even h).toSystem.rigid
  let := (A.even h).evenPart
  let := A.finite.basis.evenAlgebra
  rw [← A.index_dimension h]
  apply FiniteDepth.indexSpectrum _ A.finite.basis.even_separable
  rw [A.index_dimension h,A.index_eq,← A.finite.basis_index]
  exact A.finite.basis.positive

/-- Jones' index restriction below four for a finite-depth inclusion. -/
theorem jonesIndex_of_lt_four (small : A.jonesIndex < 4) :
    ∃ n : ℕ, 3 ≤ n ∧ A.jonesIndex = 4 * Real.cos (Real.pi / n) ^ 2 :=
  (A.indexSpectrum h).jones small

end Subfactor.Embedding.Amplification
end CatLib
