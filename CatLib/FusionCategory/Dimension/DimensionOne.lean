/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 03:10:16 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.FPCharacter
public import CatLib.Modular.MugerNondegeneracy

/-! # Fusion categories of Frobenius–Perron dimension one

The unit contributes `1` to `∑ᵢ FPdim(Xᵢ)²`, and each additional simple contributes
strictly positively. Thus dimension one detects categories generated additively by the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- The global FP dimension is one iff every simple class is the tensor unit. -/
theorem fusionGlobalFPDim_eq_one_iff_unitClass :
    fusionGlobalFPDim (C := C) k = 1 ↔ ∀ i : SimpleClass C, i = fusionUnitClass k := by
  classical
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let u := fusionUnitClass (C := C) k
  let d (i : SimpleClass C) := fusionFPDim k i.rep ^ 2
  have du : d u = 1 := by simp [d, u, fusionFPDim_iso k (fusionUnitClassRepIso (C := C) k)]
  rw [fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass C))]
  change ∑ i, d i = 1 ↔ ∀ i, i = u
  constructor
  · intro eq i
    by_contra hi
    have lt := Finset.sum_lt_sum_of_subset (f := d) (Finset.subset_univ ({u} : Finset (SimpleClass C)))
      (i := i) (Finset.mem_univ i) (by simpa using hi)
      (sq_pos_of_pos (fusionFPDim_rep_pos k i) : 0 < d i) (fun j _ _ => sq_nonneg _)
    simp [du, eq] at lt
  · intro h
    have one : (Finset.univ : Finset (SimpleClass C)) = {u} := by ext i; simp [h i]
    simp [one, du]

/-- `FPdim(C) = 1` iff each object is isomorphic to a finite direct sum of tensor units. -/
theorem fusionGlobalFPDim_eq_one_iff_sumOfTensorUnits :
    fusionGlobalFPDim (C := C) k = 1 ↔ ∀ X : C, IsSumOfTensorUnits X := by
  rw [fusionGlobalFPDim_eq_one_iff_unitClass]
  constructor
  · intro h X
    obtain ⟨n, v, ⟨e⟩⟩ := FusionCenter.exists_rep_decomposition k X
    exact ⟨n, ⟨e ≪≫ biproduct.mapIso (fun a =>
      eqToIso (congrArg SimpleClass.rep (h (v a))) ≪≫ fusionUnitClassRepIso k)⟩⟩
  · exact fun h i => unitClass_of_isSumOfTensorUnits k i (h i.rep)

end CatLib
