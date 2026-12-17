/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:35:47 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.TrivializingAlgebra
public import CatLib.CategoryTheory.Abelian.FiniteSumSplit
public import CatLib.FusionCategory.Dimension.Epimorphism

/-! # Free summands after scalar extension (EGNO 9.10.9–10)

A single trivializing algebra splits off any prescribed number of copies
of its unit up to the symmetric dimension. For any algebra object of the
original fusion category, the complement after splitting off the full FP
dimension vanishes. This last argument uses FP dimensions of the underlying
objects. It does not apply to arbitrary algebras in the ind-completion.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts
set_option backward.isDefEq.respectTransparency false
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [FusionCategory k C]

/-- A free module of rank d splits as free modules of ranks i and d-i.
Here the rank d is the symmetric dimension, obtained from trivialization. -/
theorem TrivializesByFreeModules.split [CharZero k] [SymmetricCategory C]
    {A : C} [MonObj A] {et : IsConnectedEtaleAlgebraObject k A}
    (allFree : TrivializesByFreeModules k A et) (X : C) {d i : ℕ}
    (dim : symmetricDimension k X = d) (hi : i ≤ d) :
    letI := et.1.1
    letI := RightModules.fusion k A et
    Nonempty ((rightModuleMonad A).free.obj X ≅ (⨁ fun _ : Fin i => 𝟙_ (RightModules A)) ⊞
      (⨁ fun _ : Fin (d-i) => 𝟙_ (RightModules A))) := by
  let := et.1.1
  let := RightModules.fusion k A et
  obtain ⟨n, rank, ⟨e⟩⟩ := allFree X
  have eq : n = d := by exact_mod_cast rank.symm.trans dim
  subst n
  exact ⟨e ≪≫ splitFinCopies _ hi⟩

/-- If d copies of the regular module split off X after extension to an
algebra object A in C, where FPdim(X)=d, the remaining module is zero.
No commutativity or separability assumption on A is needed here. -/
theorem RightModules.isZero_complement_of_full_rank (A : C) [MonObj A]
    (X : C) {d : ℕ} (dim : fusionFPDim k X = d) (N : RightModules A)
    (split : (rightModuleMonad A).free.obj X ≅
      (⨁ fun _ : Fin d => (rightModuleMonad A).free.obj (𝟙_ C)) ⊞ N) :
    IsZero N := by
  let U := (rightModuleMonad A).forget
  let L := (rightModuleMonad A).free.obj (𝟙_ C)
  let S := ⨁ fun _ : Fin d => L
  let e := U.mapIso split ≪≫ U.mapBiprod S N ≪≫
    biprod.mapIso (U.mapBiproduct (fun _ : Fin d => L)) (Iso.refl _)
  let P := ⨁ fun _ : Fin d => U.obj L
  have sum := fusionFPDim_kernel_add_of_epi k (biprod.snd : P ⊞ U.obj N ⟶ U.obj N)
  rw [fusionFPDim_iso k (kernelBiprodSndIso (X := P) (Y := U.obj N))] at sum
  have eq := (fusionFPDim_iso k e).trans sum
  change fusionFPDim k (X ⊗ A) = fusionFPDim k (⨁ fun _ : Fin d => (𝟙_ C) ⊗ A) + fusionFPDim k N.A at eq
  simp only [fusionFPDim_tensor, dim, fusionFPDim_biproduct, fusionFPDim_unit,
    one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at eq
  have zero : IsZero N.A := by
    by_contra nz
    linarith [fusionFPDim_pos_of_nonzero k N.A nz]
  rw [IsZero.iff_id_eq_zero]
  exact U.map_injective (zero.eq_of_src _ _)

/-- The complete complement-vanishing assertion over ℂ for all algebras
in the fusion category, without a further positivity assumption on A. -/
theorem IsPositiveSymmetric.isZero_free_complement {D : Type*} [Category* D]
    [FusionCategory ℂ D] [SymmetricCategory D] (pos : IsPositiveSymmetric D)
    (A : D) [MonObj A] (X : D) {d : ℕ} (dim : symmetricDimension ℂ X = d)
    (N : RightModules A) (split : (rightModuleMonad A).free.obj X ≅
      (⨁ fun _ : Fin d => (rightModuleMonad A).free.obj (𝟙_ D)) ⊞ N) :
    IsZero N := by
  apply RightModules.isZero_complement_of_full_rank (k := ℂ) A X _ N split
  exact_mod_cast (pos.dim_eq X).symm.trans dim

end CatLib
