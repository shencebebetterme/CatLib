/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:57:27 +08:00
-/
import CatLib.TensorCategory.ProjectiveActions

/-! # EGNO 6.1.1 and 6.1.2 with the book's hypotheses -/

noncomputable section
open CatLib CategoryTheory MonoidalCategory
open scoped Classical
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C]
  [FiniteMultitensorCategory k C]

example (P : SimpleProjectiveCovers C) (i : SimpleClass C) (Z : C)
    (s : ∀ j : SimpleClass C, ObjectCompositionSeries (j.rep ⊗ Zᘁ)) :
    letI := FiniteAbelianCategory.finite_simples (k := k) (C := C)
    P.obj i ⊗ Z ≅ P.biproduct (fun j => (s j).factors.count i) := by
  letI := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  exact P.tensorRightDecomposition k (split_of_isAlgClosed C k) i Z s

example (P : SimpleProjectiveCovers C) (i : SimpleClass C) (Z : C)
    (s : ∀ j : SimpleClass C, ObjectCompositionSeries ((ᘁZ) ⊗ j.rep)) :
    letI := FiniteAbelianCategory.finite_simples (k := k) (C := C)
    Z ⊗ P.obj i ≅ P.biproduct (fun j => (s j).factors.count i) := by
  letI := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  exact P.tensorLeftDecomposition k (split_of_isAlgClosed C k) i Z s

example (x y : GrothendieckRing C) (q : ProjectiveGrothendieckGroup C) :
    letI := FiniteAbelianCategory.finite_simples (k := k) (C := C)
    letI := Fintype.ofFinite (SimpleClass C)
    let P := SimpleProjectiveCovers.choose k C
    letI := P.leftModule k (split_of_isAlgClosed C k)
    letI := P.rightModule k (split_of_isAlgClosed C k)
    x • (MulOpposite.op y • q) = MulOpposite.op y • (x • q) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let P := SimpleProjectiveCovers.choose k C
  let := P.leftModule k (split_of_isAlgClosed C k)
  let := P.rightModule k (split_of_isAlgClosed C k)
  let := P.projectiveBimodule k (split_of_isAlgClosed C k)
  exact smul_comm _ _ _

#print axioms SimpleProjectiveCovers.decomposition
#print axioms SimpleProjectiveCovers.tensorRightDecomposition
#print axioms SimpleProjectiveCovers.tensorLeftDecomposition
#print axioms SimpleProjectiveCovers.coverClass_surjective
#print axioms SimpleProjectiveCovers.projectiveClass_shortExact
#print axioms SimpleProjectiveCovers.mapProjectives_apply
#print axioms SimpleProjectiveCovers.leftTensor_class
#print axioms SimpleProjectiveCovers.rightTensor_class
#print axioms SimpleProjectiveCovers.projectiveBimodule
