/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 17:59:06 +08:00
-/
module

public import CatLib.FusionCategory.Center.BranchGramVacuum
public import CatLib.FusionCategory.LocalModuleBranching
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear

/-! # The branching Gram matrix for local modules

For a connected étale algebra in a positive nondegenerate braided fusion
category, forgetting the action on local modules gives a Gram matrix on
the local simple classes. It commutes with the positive local S-matrix.
The proof uses the presentation of the center of all right modules by
the reversed ambient category and the local modules.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory FusionCenter Witt CentralCondensation
open scoped Classical Matrix
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

section
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] (A : C) [MonObj A]

/-- The multiplicities of ambient simples after forgetting the module action. -/
abbrev branchMatrix : Matrix (SimpleClass C) (SimpleClass (LocalModules A)) ℂ :=
  branchMatrixOver ℂ A

/-- Hom dimensions between underlying objects of local simples. -/
def branchGram : Matrix (SimpleClass (LocalModules A)) (SimpleClass (LocalModules A)) ℂ :=
  Matrix.of fun i j => (Module.finrank ℂ (i.rep.obj.A ⟶ j.rep.obj.A) : ℂ)

/-- The Gram interpretation follows from semisimplicity of the ambient category. -/
theorem branchGram_eq [Fintype (SimpleClass C)] :
    (branchMatrix A)ᵀ * branchMatrix A = branchGram A := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, branchMatrix, branchMatrixOver, branchGram,
    Matrix.of_apply, ← Nat.cast_mul, ← Nat.cast_sum]
  apply congrArg (Nat.cast : ℕ → ℂ)
  refine Eq.trans ?_ (hom_finrank_image ℂ (𝟭 C) i.rep.obj.A j.rep.obj.A).symm
  refine Finset.sum_congr rfl fun x _ => ?_
  change _ = Module.finrank ℂ (x.rep ⟶ j.rep.obj.A) * Module.finrank ℂ (i.rep.obj.A ⟶ x.rep)
  rw [← simple_hom_finrank_swap ℂ x.rep i.rep.obj.A, mul_comm]

/-- Taking the vacuum coefficient after tensoring by a free module computes
the multiplicity of the dual of the generator. -/
theorem vacuum_free_tensor [IsCommMonObj A] (X : C) (Y : RightModules A) :
    Module.finrank ℂ (𝟙_ (RightModules A) ⟶ (rightModuleMonad A).free.obj X ⊗ Y) =
      Module.finrank ℂ ((Xᘁ : C) ⟶ Y.A) := by
  let F := (rightModuleMonad A).free
  let : ExactPairing (F.obj X) (F.obj (Xᘁ : C)) := mapExactPairing F X (Xᘁ : C)
  exact (tensorLeftHomLinearEquiv ℂ (𝟙_ (RightModules A)) (F.obj X)
    (F.obj (Xᘁ : C)) Y).finrank_eq.symm.trans
    ((Linear.homCongr ℂ (ρ_ (F.obj (Xᘁ : C))) (Iso.refl Y)).finrank_eq.trans
      (adjointHomLinearEquiv ℂ (RightModules.freeAdjunction A) (Xᘁ : C) Y).finrank_eq.symm)

end

section
variable (X : Witt.Model ℂ) (A : X.C) [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)

/-- The vacuum matrix of the condensation product is the branching matrix
with the ambient rows permuted by duality. -/
theorem condensation_vacuum (i : SimpleClass X.C) (j : SimpleClass (LocalModules A)) :
    letI := h.1.1
    letI := RightModules.rigid ℂ A h.1.2
    letI := RightModules.fusion ℂ A h
    (X.condensationProduct A h).vacuumMatrix i j = branchMatrix A (fusionDualClass ℂ i) j := by
  let := h.1.1
  let := RightModules.rigid ℂ A h.1.2
  let := RightModules.fusion ℂ A h
  let := LocalModules.braidedFusion ℂ A h
  let w := X.condensationProduct A h
  let Z : SimpleClass (Center (RightModules A)) := w.simplePairs.1 (i,j)
  let e : Z.rep.1 ≅ (rightModuleMonad A).free.obj i.rep ⊗ j.rep.obj :=
    (Center.forget (RightModules A)).mapIso (w.simplePairs.2 i j) ≪≫
      whiskerRightIso ((inductionForgetIso A).app i.rep) j.rep.obj
  let d : (fusionDualClass ℂ i).rep ≅ (i.repᘁ : X.C) :=
    fusionDualClassRepIso ℂ _
  change (Restriction.vacuum (C := RightModules A) Z : ℂ) =
    (Module.finrank ℂ ((fusionDualClass ℂ i).rep ⟶ j.rep.obj.A) : ℂ)
  rw [Restriction.vacuum_eq]
  exact congrArg (Nat.cast : ℕ → ℂ) ((Linear.homCongr ℂ (Iso.refl _) e).finrank_eq.trans
    ((vacuum_free_tensor A i.rep j.rep.obj).trans (Linear.homCongr ℂ d.symm (Iso.refl _)).finrank_eq))

variable [Fintype (SimpleClass X.C)]

/-- Permuting the ambient rows does not change the Gram matrix. -/
theorem vacuum_gram :
    letI := h.1.1
    letI := RightModules.rigid ℂ A h.1.2
    letI := RightModules.fusion ℂ A h
    let w := X.condensationProduct A h
    w.vacuumMatrixᵀ * w.vacuumMatrix = branchGram A := by
  let := h.1.1
  let := RightModules.rigid ℂ A h.1.2
  let := RightModules.fusion ℂ A h
  let := LocalModules.braidedFusion ℂ A h
  let e : SimpleClass X.C ≃ SimpleClass X.C :=
    ⟨fusionDualClass ℂ, fusionDualClass ℂ, fusionDualClass_involutive ℂ,
      fusionDualClass_involutive ℂ⟩
  dsimp only
  rw [← branchGram_eq]
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Eq.trans ?_ (Equiv.sum_comp e fun a => branchMatrix A a i * branchMatrix A a j)
  refine Finset.sum_congr rfl fun a _ => congrArg₂ (· * ·) (condensation_vacuum X A h a i)
    (condensation_vacuum X A h a j)

variable [Fintype (SimpleClass (LocalModules A))]

/-- For the local factor of a pseudo-unitary Witt model the branching Gram
matrix commutes with the positive local S-matrix. -/
theorem sMatrix_branchGram_model (pu : IsPseudoUnitary X.C) :
    letI := LocalModules.braidedFusion ℂ A h
    ∀ {s : RibbonStructure (LocalModules A)}, PositiveRibbon s →
      s.sMatrix ℂ * branchGram A = branchGram A * s.sMatrix ℂ := by
  let := h.1.1
  let := RightModules.rigid ℂ A h.1.2
  let := RightModules.fusion ℂ A h
  let := LocalModules.braidedFusion ℂ A h
  intro s hs
  have pr : IsPseudoUnitary X.reverse.C := pu
  obtain ⟨r,hr⟩ := (pseudoUnitary_iff_positiveRibbon (C := X.reverse.C)).mp pr
  have hp := X.pseudoUnitary_rightModules A h pu
  rw [← vacuum_gram X A h]
  exact (X.condensationProduct A h).sMatrix_vacuum_gram hp hr hs

end

/-- The positive local S-matrix commutes with the matrix of ambient Hom
dimensions between local simples of a connected étale algebra. -/
theorem sMatrix_branchGram {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
    (nd : IsMugerNondegenerate C) (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    [Fintype (SimpleClass (LocalModules A))] {r : RibbonStructure C} (hr : PositiveRibbon r) :
    letI := braidedFusion ℂ A h
    ∀ {s : RibbonStructure (LocalModules A)}, PositiveRibbon s →
      s.sMatrix ℂ * branchGram A = branchGram A * s.sMatrix ℂ := by
  let := SimpleClass.fintype ℂ C
  intro s hs
  exact sMatrix_branchGram_model (Witt.ofCategory ℂ C nd) A h
    (pseudoUnitary_iff_positiveRibbon.mpr ⟨r,hr⟩) hs

end CatLib.LocalModules
