/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 00:39:53 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.RegularHom
public import CatLib.FusionCategory.Center.AdjunctionMultiplicities

/-! # Global FP dimension along a tensor adjunction

Expand the regular object on either side of a tensor functor `F : C ⥤ D`.
The adjunction `F ⊣ U` transposes the two multiplicity matrices. In particular
the weighted dimensions of the underlying target simples sum to `FPdim(C)`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [FusionCategory k C] [FusionCategory k D]

/-- The global FP dimension is nonnegative since it sums squares over the simple objects. -/
theorem fusionGlobalFPDim_nonneg : 0 ≤ fusionGlobalFPDim (C := C) k := by
  let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  rw [fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass C))]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Decompose the dimension of a left adjoint image using the matrix
of the right adjoint. -/
theorem fusionFPDim_adjoint_row [Fintype (SimpleClass D)]
    {F : C ⥤ D} {U : D ⥤ C} [F.Additive] [F.Linear k] (adj : F ⊣ U) (i : SimpleClass C) :
    fusionFPDim k (F.obj i.rep) = ∑ j : SimpleClass D,
      (Module.finrank k (i.rep ⟶ U.obj j.rep) : ℝ) * fusionFPDim k j.rep := by
  rw [fusionFPDim_sum_simples]
  apply Finset.sum_congr rfl
  intro j _
  rw [simple_hom_finrank_swap k j.rep, ← (FusionCenter.adjointHomLinearEquiv k adj i.rep j.rep).finrank_eq]

/-- A linear adjunction transposes multiplicities. Pairing its two matrices
with the simple dimensions gives `∑ᵢ dᵢ d(Fi) = ∑ⱼ dⱼ d(Uj)`. -/
theorem fusionFPDim_adjoint_pairing [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    {F : C ⥤ D} {U : D ⥤ C} [F.Additive] [F.Linear k] (adj : F ⊣ U) :
    ∑ i : SimpleClass C, fusionFPDim k (F.obj i.rep) * fusionFPDim k i.rep =
      ∑ j : SimpleClass D, fusionFPDim k j.rep * fusionFPDim k (U.obj j.rep) := by
  calc
    _ = ∑ i : SimpleClass C, ∑ j : SimpleClass D, fusionFPDim k j.rep *
        ((Module.finrank k (i.rep ⟶ U.obj j.rep) : ℝ) * fusionFPDim k i.rep) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [fusionFPDim_adjoint_row k adj i]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, ← fusionFPDim_sum_simples]

/-- For a linear tensor functor with right adjoint `U`,
`FPdim(C) = ∑_j FPdim_D(j) FPdim_C(Uj)` over target simples. -/
theorem fusionGlobalFPDim_adjoint_sum [Fintype (SimpleClass D)]
    {F : C ⥤ D} {U : D ⥤ C} [F.Additive] [F.Linear k] [F.Monoidal] (adj : F ⊣ U) :
    fusionGlobalFPDim (C := C) k = ∑ j : SimpleClass D, fusionFPDim k j.rep * fusionFPDim k (U.obj j.rep) := by
  let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  rw [← fusionFPDim_adjoint_pairing k adj, fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass C))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [fusionFPDim_map k F (fun X Y => (Functor.Monoidal.μIso F X Y).symm) (Functor.Monoidal.εIso F).symm]
    exact sq _

/-- A linear tensor equivalence preserves the sum of squared simple dimensions. -/
theorem fusionGlobalFPDim_equivalence (E : C ≌ D) [E.functor.Monoidal]
    [E.functor.Additive] [E.functor.Linear k] : fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := D) k := by
  let := FiniteAbelianCategory.finite_simples (C := D) (k := k)
  let := Fintype.ofFinite (SimpleClass D)
  rw [fusionGlobalFPDim_adjoint_sum k E.toAdjunction,
    fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass D))]
  apply Finset.sum_congr rfl
  intro j _
  have e := fusionFPDim_map k E.functor (fun X Y => (Functor.Monoidal.μIso E.functor X Y).symm)
    (Functor.Monoidal.εIso E.functor).symm (E.inverse.obj j.rep)
  have c : E.functor.obj (E.inverse.obj j.rep) ≅ j.rep := E.counitIso.app _
  rw [← e, fusionFPDim_iso k c]
  exact (sq _).symm

end CatLib
