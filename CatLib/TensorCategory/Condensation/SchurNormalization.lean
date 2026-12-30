/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:01:20 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.SchurPerron
public import CatLib.TensorCategory.Condensation.CoisometricAction
public import CatLib.CategoryTheory.Dagger.Polar.Iso

/-! # Normalizing a multiplicity-free separable algebra

An invertible positive convolution idempotent changes the metric on the
algebra object. After transporting multiplication along its inverse square
root the product is coisometric, which forces the dagger Frobenius law.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSchur
open CategoryTheory Category MonoidalCategory MonObj CStarCategory Limits
open UnitaryMonoidalCategory DaggerCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
variable {C : Type*} [Category* C] [UFC C]

theorem normalized_of_idempotent {A : C} [MonObj A] (e : A ≅ A)
    (p : convolution (dagger e.hom ≫ e.hom) (dagger e.hom ≫ e.hom) =
      dagger e.hom ≫ e.hom) :
    let := MonObj.ofIso e.symm
    IsNormalizedQSystem A := by
  suffices co : IsCoisometry ((e.hom ⊗ₘ e.hom) ≫ μ[A] ≫ e.inv) by
    let := MonObj.ofIso e.symm
    exact IsCoisometry.normalizedQSystem co
  unfold IsCoisometry
  simp only [dagger_comp,tensor_dagger,assoc,tensorHom_comp_tensorHom_assoc]
  unfold convolution at p
  have q := p =≫ e.inv
  simp only [assoc,Iso.hom_inv_id,comp_id] at q
  rw [q,← dagger_comp,e.hom_inv_id,dagger_id]

/-- A nonzero multiplicity-free separable algebra in a unitary fusion
category is isomorphic to a normalized Q-system. -/
theorem exists_normalized (A : C) [MonObj A] (sep : IsSeparableAlgebraObject A)
    (n : η[A] ≠ 0) (h : Commuting A) :
    ∃ e : A ≅ A, letI := MonObj.ofIso e
                 IsNormalizedQSystem A := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  have s : ScalarUnit C := TensorCategory.bijective_algebraMap_end_of_simple ℂ (𝟙_ C)
  let : Simple (RightModules.regular A) :=
    RightModules.simple_regular_of_finrank_one ℂ A (RightModules.semisimple_of_fusion ℂ sep _)
      (connected_of_commuting s h n)
  obtain ⟨r,⟨E⟩⟩ := exists_coordinates_of_positive s h (haar_positive_of_simple s n)
  obtain ⟨i,_⟩ := E.exists_jones s n
  let : Nonempty (Fin r) := ⟨i⟩
  obtain ⟨x,hx,ix,prod⟩ := E.exists_idempotent
  let := root_iso hx
  refine ⟨(asIso (root hx)).symm, normalized_of_idempotent _ ?_⟩
  simp only [asIso_hom,(root_positive hx).adjoint,root_square]
  exact prod

end CatLib.QuantumSchur
