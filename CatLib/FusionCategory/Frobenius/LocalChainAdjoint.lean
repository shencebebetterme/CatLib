/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:28:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalChainPowers
public import CatLib.FusionCategory.Dimension.Epimorphism
public import CatLib.CategoryTheory.Abelian.FiniteProjectiveGenerator

/-! # Conjugation preserves the adjoint subcategory -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalChain
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- For a simple constituent Z of XY, adjunction makes XY a summand
of (XX*) Z. Thus the square of XY lies in the adjoint subcategory,
even though XY need not be simple. -/
theorem adjoint_pair {X Y : C} [Simple X] [Simple Y] (hy : generated X Y) :
    preimage X (adjointSubcategory (generated X)) (Y ⊗ Yᘁ) := by
  have nz : ¬ IsZero (X ⊗ Y) := by
    intro zero
    have e := fusionFPDim_of_isZero ℂ zero
    rw [fusionFPDim_tensor] at e
    exact (mul_pos (fusionFPDim_pos_of_nonzero ℂ X (Simple.not_isZero X))
      (fusionFPDim_pos_of_nonzero ℂ Y (Simple.not_isZero Y))).ne' e
  obtain ⟨Z,sz,f,m⟩ := (LocallyFinite.finite_length (k := ℂ) (X ⊗ Y)).exists_simple_mono nz
  have hf : f ≠ 0 := fun h => id_nonzero Z ((cancel_mono f).mp (by simp [h]))
  let E := tensorLeftHomLinearEquiv ℂ Z X (Xᘁ : C) Y
  let p := E.symm f
  have hp : p ≠ 0 := fun h => hf (E.symm.injective (h.trans (map_zero E.symm).symm))
  let := epi_of_nonzero_to_simple hp
  let e : Retract (X ⊗ Y) ((X ⊗ Xᘁ) ⊗ Z) :=
    ((retractEpi p).map (tensorLeft X)).trans (Retract.ofIso (α_ X _ _).symm)
  have hz := (generated_tensor X).of_mono f ((generated_tensor X).tensor (mem_generated X) hy)
  have ha := adjoint_tensor X
  have hxx := adjoint_mem (mem_generated X)
  have hzz := adjoint_mem hz
  have hfull := ha.of_iso (squareProduct (X ⊗ Xᘁ) Z).symm
    (ha.tensor hxx (ha.tensor hzz (ha.dual hxx).2))
  exact ha.of_iso (squareProduct X Y) (of_retract ha (retractTensor e (retractDual e)) hfull)

theorem adjoint_stable (X : C) [Simple X] :
    adjointSubcategory (generated X) ≤ preimage X (adjointSubcategory (generated X)) := by
  have q := preimage_tensor (adjoint_tensor X) (adjoint_mem (mem_generated X))
  intro U hu
  refine hu _ q (q.serre ℂ) ?_
  rintro _ ⟨Y,hy,sy,⟨e⟩⟩
  exact q.of_iso e.symm (adjoint_pair hy)

attribute [local instance 2000] RightRigidCategory.rightDual

def generatorZero (X : C) : generator X 0 ≅ 𝟙_ C :=
  λ_ _ ≪≫ FusionCenter.unitRightDual

theorem generator_mem_adjoint (X : C) [Simple X] (k : ℕ) :
    adjointSubcategory (generated X) (generator X k) := by
  have ha := adjoint_tensor X
  induction k with
  | zero => exact ha.of_iso (generatorZero X).symm ha.unit
  | succ k ih =>
    exact ha.of_iso (squareProduct X (tensorPowerObject X k)).symm (adjoint_stable X _ ih)

theorem chain_le_adjoint (X : C) [Simple X] (k : ℕ) :
    chain X k ≤ adjointSubcategory (generated X) :=
  generated_le (adjoint_tensor X) (generator_mem_adjoint X k)

end CatLib.Frobenius.LocalChain
