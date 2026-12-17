/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:35:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DeligneTrace
public import CatLib.FusionCategory.Frobenius.Boundedness

/-! # A local matrix criterion for the diagonal estimate

A proposed endomorphism in the Deligne product can be recognized by
its closed traces. In a finite-dimensional form of its endomorphism
algebra, only one matrix needs to be controlled at each place. All
powers and scalar extraction then follow formally.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter NumberField
open scoped TensorProduct CategoryTheory.Prod
attribute [local instance] FusionCategory.reverseTensor

universe v
variable {C E : Type*} [Category.{v} C] [Category.{v} E]
    [FusionCategory ℂ C] [FusionCategory ℂ E]
    (T : DeligneTensorProduct.{v,v+1} ℂ C Cᴹᵒᵖ E) (p : PivotalStructure C)
    {V : C} (D : ℂ) (K : IntermediateField ℚ ℂ) [NumberField K]
local notation "J" => T.tensor.obj

/-- Transport a bound in the genuine Deligne product back to the tensor
coordinates of the diagonal algebra. -/
theorem boundedDiagonal_of_deligne
    (h : HasBoundedCoordinates K (fun n : ℕ ↦ deligneDiagonal ℂ T p V D ^ n)) :
    BoundedDiagonal p V D := by
  have hb := h.map ((deligneEndEquiv ℂ T V).symm.toLinearMap.restrictScalars K)
  change HasBoundedCoordinates K (fun n : ℕ ↦
    (deligneEndEquiv ℂ T V).symm (deligneDiagonal ℂ T p V D ^ n)) at hb
  simp only [deligneDiagonal_pow, AlgEquiv.symm_apply_apply] at hb
  exact ⟨K, inferInstance, hb⟩

variable [T.tensor.obj.Monoidal] (q : PivotalStructure E)
    (hL : ∀ (X : C) [Simple X],
      pivotalDimension ℂ q (T.tensor.obj.obj (X, 𝟙_ Cᴹᵒᵖ)) = pivotalDimension ℂ p X)
    (hR : ∀ (Y : C) [Simple Y],
      pivotalDimension ℂ q (T.tensor.obj.obj (𝟙_ C, mop Y)) = pivotalDimension ℂ p Y)
include hL hR

/-- It suffices to have the closing formula and an integral matrix for
left multiplication at each finite place. The matrix basis may depend
on the place and be chosen after extension to a valued field. -/
theorem boundedDiagonal_of_local_matrices
    {A : Type*} [Ring A] [Algebra K A] [FiniteDimensional K A]
    (φ : A →ₐ[K] End (T.tensor.obj.obj (V, mop V))) (t : A)
    (ht : ∀ a b : V ⟶ V, comparisonTrace ℂ q.iso _
      ((J).map (a ×ₘ b.mop) ≫ (φ t).asHom) = D * comparisonTrace ℂ p.iso V (a ≫ b))
    (L : FinitePlace K → Type*) [∀ v, Field (L v)] [∀ v, Algebra K (L v)]
    (w : ∀ v, AbsoluteValue (L v) ℝ) (hu : ∀ v, IsNonarchimedean (w v))
    (hw : ∀ v x, w v (algebraMap K (L v) x) = v x)
    {ι : FinitePlace K → Type*} [∀ v, Fintype (ι v)]
    (b : ∀ v, Module.Basis (ι v) (L v) (L v ⊗[K] A))
    (hb : ∀ v i j, w v ((b v).repr ((Algebra.lmul K A t).baseChange (L v) (b v j)) i) ≤ 1) :
    BoundedDiagonal p V D := by
  apply boundedDiagonal_of_deligne T p D K
  have eq := (deligneTrace_iff ℂ T p q hL hR D (φ t)).mp ht
  rw [← eq]
  simpa only [AlgHom.toLinearMap_apply, map_pow] using
    (HasBoundedCoordinates.powers_of_local_matrix t L w hu hw b hb).map φ.toLinearMap

end CatLib.Frobenius
