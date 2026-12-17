/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 15:04:37 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Condensation
public import CatLib.FusionCategory.Dimension.Epimorphism
public import CatLib.TensorCategory.Module.ModuleBaseChange

/-! # Algebra morphisms out of connected étale algebras

Restrict scalars along f : A → B. The map from the simple regular module
A to B is a split monomorphism. Equality of FP dimensions makes it invertible.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits MonObj
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] {A B : C} [MonObj A] [MonObj B]

/-- Connectedness gives a nonzero carrier since dim Hom(𝟙,A) = 1. -/
theorem IsConnectedEtaleAlgebraObject.not_isZero (h : IsConnectedEtaleAlgebraObject k A) :
    ¬ IsZero A := by
  intro z
  let : Subsingleton (𝟙_ C ⟶ A) := ⟨fun f g => z.eq_of_tgt f g⟩
  exact Nat.zero_ne_one ((Module.finrank_zero_of_subsingleton (R := k)).symm.trans h.2)

/-- Any algebra map A → B from a connected étale algebra to a nonzero
algebra splits as a morphism in C, by simplicity of A_A. -/
theorem IsConnectedEtaleAlgebraObject.splitMono (h : IsConnectedEtaleAlgebraObject k A)
    (f : A ⟶ B) [IsMonHom f] (nz : ¬ IsZero B) : IsSplitMono f := by
  let := h.1.1
  let := RightModules.fusion k A h
  let := RightModules.rigid k A h.1.2
  let R := RightModules.regular A
  let : Simple R := RightModules.simple_unit k A h
  let N := (RightModules.restrictScalars f).obj (RightModules.regular B)
  let g : R ⟶ N := ⟨f, by
    change f ▷ A ≫ B ◁ f ≫ μ[B] = μ[A] ≫ f
    rw [IsMonHom.mul_hom, MonoidalCategory.tensorHom_def, Category.assoc]⟩
  have ng : g ≠ 0 := by
    intro eq
    have z : f = 0 := congrArg (fun t : R ⟶ N => t.f) eq
    have u := IsMonHom.one_hom f
    rw [z,comp_zero] at u
    apply nz
    apply IsZero.of_epi_eq_zero (λ_ B).hom
    rw [← MonObj.one_mul, ← u, MonoidalPreadditive.zero_whiskerRight, zero_comp]
  let := mono_of_nonzero_from_simple ng
  let := FusionCategory.projective k R
  let := injective_of_projective R
  exact IsSplitMono.mk' ⟨(Injective.factorThru (𝟙 R) g).f,
    congrArg (fun t : R ⟶ R => t.f) (Injective.comp_factorThru (𝟙 R) g)⟩

variable [IsAlgClosed k]

/-- A unital algebra map between Lagrangian algebras is invertible, since
both carriers have FP dimension √FPdim(C). -/
theorem IsLagrangianAlgebra.isIso (ha : IsLagrangianAlgebra k A) (hb : IsLagrangianAlgebra k B)
    (f : A ⟶ B) [IsMonHom f] : IsIso f := by
  let := ha.1.splitMono f hb.1.not_isZero
  have dim := (sq_eq_sq₀ (fusionFPDim_pos_of_nonzero k A ha.1.not_isZero).le
    (fusionFPDim_pos_of_nonzero k B hb.1.not_isZero).le).mp (ha.2.trans hb.2.symm)
  let := isIso_of_epi_of_fusionFPDim k (retraction f) dim.symm
  exact IsIso.of_mono_retraction f

end CatLib
