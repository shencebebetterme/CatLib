/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module
public import CatLib.FusionCategory.FusionCategoryIntegrality

public import CatLib.Models.FiniteVectorSpaces
public import CatLib.FusionCategory.Grothendieck.FusionRules

/-! # Frobenius–Perron dimensions of finite-dimensional vector spaces -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped Classical

namespace CatLib.FiniteVectorSpaces

universe u
variable (k : Type u) [Field k]

attribute [local instance] simple_line

/-- The tensor unit is the only simple class. In its one-element basis the
matrix for tensoring with `V` is the scalar matrix of ordinary dimension. -/
theorem fusionMatrix_eq_finrank (V : FGModuleCat.{u} k) :
    fusionMatrix k V = (Module.finrank k V : Matrix _ _ ℕ) := by
  ext i j
  have hij : i = j := (simpleClass_eq_line k i).trans (simpleClass_eq_line k j).symm
  subst j
  obtain ⟨e⟩ := line_iso_simple k i.rep
  let t : V ⊗ i.rep ≅ V := (Iso.refl V ⊗ᵢ e.symm) ≪≫ ρ_ V
  let h : (FGModuleCat.of k k ⟶ V) ≃ₗ[k] V :=
    InducedCategory.homLinearEquiv ≪≫ₗ ModuleCat.homLinearEquiv ≪≫ₗ
      LinearMap.ringLmapEquivSelf k k V
  change Module.finrank k (i.rep ⟶ V ⊗ i.rep) = _
  rw [(Linear.homCongr k e.symm t).finrank_eq, h.finrank_eq]
  simp [Matrix.natCast_apply]

variable [IsAlgClosed k]

/-- The FP dimension of a finite-dimensional space `V` equals its dimension
over `k`: the spectrum of the scalar fusion matrix consists of that scalar. -/
theorem fusionFPDim_eq_finrank (V : FGModuleCat.{u} k) :
    fusionFPDim k V = Module.finrank k V := by
  let I := SimpleClass (FGModuleCat.{u} k)
  let : Nonempty I := ⟨SimpleClass.of (FGModuleCat.of k k)⟩
  let : Finite I := FiniteAbelianCategory.finite_simples (k := k)
  let := Fintype.ofFinite I
  let := FusionCategory.ofExisting k (FGModuleCat.{u} k)
  rw [fusionFPDim_eq_spectralRadius, fusionMatrix_eq_finrank]
  have scalar : ((Module.finrank k V : Matrix I I ℕ).map (Nat.castRingHom ℂ)) =
      algebraMap ℂ (Matrix I I ℂ) (Module.finrank k V) := by
    simp [Matrix.map_natCast, Matrix.diagonal_natCast]
  rw [scalar, spectralRadius_eq_of_unital, spectrum.scalar_eq]
  simp

/-- The global FP dimension of the category of finite-dimensional spaces is
one, since its only simple class is the one-dimensional line. -/
theorem fusionGlobalFPDim_eq_one :
    fusionGlobalFPDim (C := FGModuleCat.{u} k) k = 1 := by
  let I := SimpleClass (FGModuleCat.{u} k)
  let : Unique I := ⟨⟨SimpleClass.of (FGModuleCat.of k k)⟩, simpleClass_eq_line k⟩
  have rank (i : I) : Module.finrank k i.rep = 1 := by
    obtain ⟨e⟩ := line_iso_simple k i.rep
    rw [← (FGModuleCat.isoToLinearEquiv e).finrank_eq]
    exact Module.finrank_self k
  simp [fusionGlobalFPDim_eq_sum, fusionFPDim_eq_finrank, rank]

end CatLib.FiniteVectorSpaces
