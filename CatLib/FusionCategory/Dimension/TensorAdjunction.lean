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

omit [IsAlgClosed k] in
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

/-- The regular weight of a target is the dimension of its image
under a right adjoint. -/
theorem regularHomWeight_adjoint [Fintype (SimpleClass C)]
    {F : C ⥤ D} {U : D ⥤ C} [F.Additive] [F.Linear k] (adj : F ⊣ U) (Y : D) :
    regularHomWeight k F Y = fusionFPDim k (U.obj Y) := by
  rw [regularHomWeight,fusionFPDim_sum_simples]
  apply Finset.sum_congr rfl
  intro i _
  rw [(FusionCenter.adjointHomLinearEquiv k adj i.rep Y).finrank_eq,mul_comm]

/-- Pair the simple multiplicity matrix of any functor with the two
vectors of FP dimensions. No adjoint is needed. -/
theorem regularHomWeight_pairing [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    (F : C ⥤ D) :
    ∑ i : SimpleClass C, fusionFPDim k (F.obj i.rep) * fusionFPDim k i.rep =
      ∑ j : SimpleClass D, fusionFPDim k j.rep * regularHomWeight k F j.rep := by
  simp_rw [fusionFPDim_sum_simples k (F.obj _),Finset.sum_mul,regularHomWeight,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [simple_hom_finrank_swap k j.rep]
  ring

/-- The regular weights along any additive tensor functor have total
dimension equal to that of the source. -/
theorem fusionGlobalFPDim_regular_sum [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    (F : C ⥤ D) [F.Additive] [F.Monoidal] :
    fusionGlobalFPDim (C := C) k =
      ∑ j : SimpleClass D, fusionFPDim k j.rep * regularHomWeight k F j.rep := by
  rw [← regularHomWeight_pairing k F, fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass C))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [fusionFPDim_map k F (fun X Y => (Functor.Monoidal.μIso F X Y).symm) (Functor.Monoidal.εIso F).symm]
    exact sq _

/-- A linear adjunction transposes multiplicities. Pairing its two matrices
with the simple dimensions gives `∑ᵢ dᵢ d(Fi) = ∑ⱼ dⱼ d(Uj)`. -/
theorem fusionFPDim_adjoint_pairing [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    {F : C ⥤ D} {U : D ⥤ C} [F.Additive] [F.Linear k] (adj : F ⊣ U) :
    ∑ i : SimpleClass C, fusionFPDim k (F.obj i.rep) * fusionFPDim k i.rep =
      ∑ j : SimpleClass D, fusionFPDim k j.rep * fusionFPDim k (U.obj j.rep) := by
  simpa only [regularHomWeight_adjoint k adj] using regularHomWeight_pairing k F

/-- For a linear tensor functor with right adjoint `U`,
`FPdim(C) = ∑_j FPdim_D(j) FPdim_C(Uj)` over target simples. -/
theorem fusionGlobalFPDim_adjoint_sum [Fintype (SimpleClass D)]
    {F : C ⥤ D} {U : D ⥤ C} [F.Additive] [F.Linear k] [F.Monoidal] (adj : F ⊣ U) :
    fusionGlobalFPDim (C := C) k = ∑ j : SimpleClass D, fusionFPDim k j.rep * fusionFPDim k (U.obj j.rep) := by
  let := SimpleClass.fintype k C
  simpa only [regularHomWeight_adjoint k adj] using fusionGlobalFPDim_regular_sum k F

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
