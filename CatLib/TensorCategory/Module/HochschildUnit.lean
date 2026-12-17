/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:56:36 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildKernel

/-! # The first differential for the canonical internal algebra -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom MonObj
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

universe v
variable (k : Type*) [Field k]
section
variable {E : Type*} [Category* E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  [MonoidalPreadditive E] [MonoidalLinear k E]

/-- The unit is a Hochschild zero-cocycle with regular coefficients. -/
theorem differential_algebraUnit (A : Mon E) :
    differential A k (Bimod.regular A) 0 η[A.X] = 0 := by
  rw [differential_eq]
  change (A.X ◁ η[A.X] ≫ μ[A.X]) - (0 : A.X ⊗ (𝟙_ E) ⟶ 𝟙_ E) ≫ η[A.X] -
    ((-1 : ℤ)^0) • (((ρ_ A.X).hom ≫ (λ_ A.X).inv) ≫ η[A.X] ▷ A.X ≫ μ[A.X]) = (0 : A.X ⊗ (𝟙_ E) ⟶ A.X)
  simp [Category.assoc]

end
variable {C E : Type*} [Category.{v} C] [Category.{v} E] [Abelian E] [Linear k E]
  [MonoidalCategory E] [FiniteTensorCategory k C] [MonoidalLeftAction E C]
  [(actionRight E (𝟙_ C)).Additive] [(actionRight E (𝟙_ C)).Linear k] {A : E}
  (h : ModuleInternalHom E (𝟙_ C) (𝟙_ C) A)

/-- The internal identity is the identity of the ordinary tensor unit under (7.82). -/
@[simp] theorem degreeZero_unit : degreeZero k h η[(endAlgebra h).X] = 𝟙 _ := by
  have ev : actingHomLinearEquiv k h _ η[(endAlgebra h).X] = h.homEquiv (identity h) :=
    (h.homEquiv_eq (identity h)).symm
  simp only [degreeZero, LinearEquiv.trans_apply, Linear.homCongr_apply, Iso.refl_hom, Category.comp_id]
  exact (congrArg ((λₗ[E] (𝟙_ C)).inv ≫ ·) ev).trans (by
    change (λₗ[E] (𝟙_ C)).inv ≫ h.homEquiv (h.homEquiv.symm _) = 𝟙 _
    rw [Equiv.apply_symm_apply,Iso.inv_hom_id])

/-- For an EGNO tensor category every zero-cochain of the canonical algebra is a cocycle. -/
theorem differential_zero [MonoidalPreadditive E] [MonoidalLinear k E] (f : 𝟙_ E ⟶ A) :
    differential (endAlgebra h) k (Bimod.regular (endAlgebra h)) 0 f = 0 := by
  obtain ⟨r,hr⟩ := (IsTensorCategory.unit_scalars (k := k) (C := C)).surjective (End.of (degreeZero k h f))
  have hf : f = r • η[(endAlgebra h).X] := by
    apply (degreeZero k h).injective
    rw [map_smul,degreeZero_unit]
    exact congrArg CategoryTheory.End.asHom hr.symm
  rw [hf,map_smul,differential_algebraUnit,smul_zero]

end CatLib.InternalHochschild
