/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module
public import CatLib.FusionCategory.FusionCategoryIntegrality

public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable
public import CatLib.FusionRing.Table.Spectral
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! # Frobenius–Perron dimension under a change of simple labels

The transposed regular matrices for the numbered multiplication table compute the
simple-object and global FP dimensions defined in the tensor-categories development.
-/
@[expose] public section

open CategoryTheory CatLib
open scoped Classical

namespace CatLib

private theorem radius_reindex {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (A : Matrix I I ℂ) :
    spectralRadius ℂ (A.reindex e e) = spectralRadius ℂ A := by
  simp only [spectralRadius_eq_of_unital]
  have hs : spectrum ℂ (A.reindex e e) = spectrum ℂ A := by
    ext μ
    simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_reindex]
  rw [hs]

/-- A relabeling of multiplication tables carries the FP dimension of each basis vector
to that of its new label. -/
theorem FusionTable.fpDim_relabel {n : ℕ} {s t : FusionTable n} (e : Equiv.Perm (Fin n))
    (he : ∀ i j k, s i j k = t (e i) (e j) (e k)) (i : Fin n) : s.fpDim i = t.fpDim (e i) := by
  let M := (t.characterMatrix (e i)).map Complex.ofReal
  have hm : (s.characterMatrix i).map Complex.ofReal = M.reindex e.symm e.symm := by
    ext j k
    change ((s i j k : ℝ) : ℂ) = ((t (e i) (e j) (e k) : ℝ) : ℂ)
    rw [he]
  unfold FusionTable.fpDim
  rw [hm, radius_reindex]

/-- The global FP dimension is invariant under isomorphism of tables. -/
theorem FusionTable.Isomorphic.globalFPDim_eq {n : ℕ} {s t : FusionTable n} (h : s.Isomorphic t) :
    s.globalFPDim = t.globalFPDim := by
  obtain ⟨e, he⟩ := h
  exact Fintype.sum_equiv e _ _ (fun i => congrArg (· ^ 2) (FusionTable.fpDim_relabel e he i))

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]
    {n : ℕ} (e : Fin n ≃ SimpleClass C)

/-- Numbering the simples does not affect the spectral dimension of a simple representative. -/
theorem categoryTable_fpDim (i : Fin n) :
    (categoryTable k e).fpDim i = fusionFPDim k (e i).rep := by
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  let M := (fusionMatrix k (e i).rep).map (Nat.castRingHom ℂ)
  have hm : ((categoryTable k e).characterMatrix i).map Complex.ofReal =
      M.transpose.reindex e.symm e.symm := by
    ext j l
    change ((fusionMultiplicity k (e i).rep (e j).rep (e l).rep : ℝ) : ℂ) = _
    norm_cast
  unfold FusionTable.fpDim
  let := FusionCategory.ofExisting k C
  rw [hm, radius_reindex, Matrix.spectralRadius_transpose, fusionFPDim_eq_spectralRadius]

/-- Numbering the simples computes the global FP dimension of the original category. -/
theorem categoryTable_globalFPDim : (categoryTable k e).globalFPDim = fusionGlobalFPDim (C := C) k := by
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  rw [fusionGlobalFPDim_eq_sum]
  exact Fintype.sum_equiv e _ _ fun i => congrArg (· ^ 2) (categoryTable_fpDim k e i)

end CatLib
