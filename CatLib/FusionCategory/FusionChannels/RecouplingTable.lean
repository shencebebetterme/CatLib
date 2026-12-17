/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable
public import CatLib.FusionCategory.FusionChannels.LineProduct
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # The Grothendieck table of a multiplicity-free recoupling system

Maps from a homogeneous line are specified by the image of its generator.
In the tensor of two lines, the target fiber therefore counts exactly the
allowed channels with the given input and output labels.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open CatLib.FusionChannels
open scoped TensorProduct
namespace CatLib

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]

/-- Evaluation at the homogeneous generator identifies maps from a line
with the target's fiber in that degree. -/
def lineHomEquivFiber (c : I) (V : GradedVec k I) :
    (GradedVec.line k c ⟶ V) ≃ₗ[k] Fiber V c where
  toFun f := component f c (lineOne c)
  invFun v := hom fun i =>
    if h : i = c then by
      subst i
      exact (LinearMap.proj ⟨rfl⟩).smulRight v
    else 0
  left_inv f := by
    apply from_line_ext
    simp
    exact one_smul k _
  right_inv v := by
    simp
    exact one_smul k _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype I] in
private theorem lineFiber_finrank (a i : I) :
    Module.finrank k (Fiber (GradedVec.line k a) i) = if a = i then 1 else 0 := by
  classical
  change Module.finrank k (PLift (a = i) → k) = _
  rw [Module.finrank_pi]
  by_cases eq : a = i <;> simp [eq]

/-- The multiplicity of the line with label c in a tensor of two lines is
one precisely when the corresponding channel is present. -/
theorem lineTensor_multiplicity (N : FusionChannels I) (a b c : I) :
    Module.finrank k (GradedVec.line k c ⟶ N.tensor (GradedVec.line k a) (GradedVec.line k b)) =
      if N.allows a b c then 1 else 0 := by
  classical
  rw [(lineHomEquivFiber c _).finrank_eq]
  change Module.finrank k ((p : N.Inputs c) →
    Fiber (GradedVec.line k a) p.1.1 ⊗[k] Fiber (GradedVec.line k b) p.1.2) = _
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_tensorProduct, lineFiber_finrank]
  by_cases allowed : N.allows a b c
  · let x : N.Inputs c := ⟨(a,b),allowed⟩
    rw [Finset.sum_eq_single x]
    · simp [x,allowed]
    · rintro ⟨⟨i,j⟩,hij⟩ _ ne
      by_cases h : a = i
      · subst i
        have : b ≠ j := fun eq => ne (by subst j; rfl)
        simp [this]
      · simp [h]
    · simp
  · rw [ite_eq_right allowed]
    apply Finset.sum_eq_zero
    rintro ⟨⟨i,j⟩,hij⟩ _
    by_cases h : a = i
    · subst i
      have : b ≠ j := fun eq => allowed (eq ▸ hij)
      simp [this]
    · simp [h]

/-- Numbering a recoupling category by its homogeneous lines gives exactly
its Boolean fusion rules as the table of the actual category. -/
theorem recoupling_categoryTable {n : ℕ} {N : FusionChannels I}
    (A : N.Recoupling k) (e : Fin n ≃ I) :
    categoryTable (C := A.Space) k (e.trans (GradedVec.simpleClassEquiv k)) =
      fun i j l => if N.allows (e i) (e j) (e l) then 1 else 0 := by
  funext i j l
  let L (a : I) : A.Space := GradedVec.line k a
  let lab : I ≃ SimpleClass A.Space := GradedVec.simpleClassEquiv k
  let (a : I) : Simple (L a) := GradedVec.simple_line k a
  let φ (a : I) : (lab a).rep ≅ L a := SimpleClass.repOfIso (L a)
  change fusionMultiplicity (C := A.Space) k (lab (e i)).rep (lab (e j)).rep (lab (e l)).rep = _
  rw [fusionMultiplicity_congr (C := A.Space) k (φ (e i)) (φ (e j)) (φ (e l))]
  exact lineTensor_multiplicity N _ _ _

end CatLib
