/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:50:28 +08:00
-/
module

public import CatLib.FusionCategory.CondensableOrder
public import CatLib.FusionCategory.Dimension.FiniteSum
public import CatLib.FusionCategory.Dimension.Gap
public import CatLib.FusionCategory.Dimension.LocalGlobal
public import CatLib.FusionCategory.Frobenius.FiberPairing

/-! # A large simple summand forces a Lagrangian algebra

An étale algebra containing a simple J distinct from the unit has FP
dimension at least 1 + FPdim(J). The splitting argument is generalized
from Ce Shen's `CatLib.FusionCategory.ModularHeight.SpinBoson`.
-/

@[expose] public section
namespace CatLib.IsConnectedEtaleAlgebraObject
open CategoryTheory MonoidalCategory Limits MonObj
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] {A J : C} [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject k A)
    [Simple J] {j : J ⟶ A} (hj : j ≠ 0) (hne : ¬ Nonempty (J ≅ 𝟙_ C))

include ha hj hne in
/-- The inclusion of the unit and a distinct simple summand splits. -/
theorem splitMono_unit_simple : IsSplitMono (biprod.desc η[A] j) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  obtain ⟨p,hp⟩ := Frobenius.FiberPairing.exists_retraction k ha
  let := mono_of_nonzero_from_simple hj
  let := projective_of_semisimple (IsMultifusionCategory.semisimple k) J
  let := injective_of_projective J
  let q := Injective.factorThru (𝟙 J) j
  have hq : j ≫ q = 𝟙 J := Injective.comp_factorThru ..
  have eq : η[A] ≫ q = 0 := by
    by_contra h
    let := isIso_of_hom_simple h
    exact hne ⟨(asIso (η[A] ≫ q)).symm⟩
  have ep : j ≫ p = 0 := by
    by_contra h
    let := isIso_of_hom_simple h
    exact hne ⟨asIso (j ≫ p)⟩
  exact IsSplitMono.mk' ⟨biprod.lift p q, by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [hp,hq,eq,ep]⟩

variable [IsAlgClosed k] [CharZero k] (nd : IsMugerNondegenerate C)
include ha nd

omit [Simple J] in
theorem fpDim_sq_le : fusionFPDim k A ^ 2 ≤ fusionGlobalFPDim (C := C) k := by
  let := LocalModules.braidedFusion k A ha
  let := (LocalModules.braidedFusion k A ha).rigid
  have pos := fusionFPDim_pos_of_nonzero k A ha.not_isZero
  have le := one_le_fusionGlobalFPDim k (LocalModules A)
  rwa [LocalModules.globalFPDim k A ha nd,le_div_iff₀ (sq_pos_of_pos pos),_root_.one_mul] at le

include hj hne in
/-- The actual sum inclusion is an isomorphism at the dimension bound. -/
theorem lagrangian_of_large_summand
    (large : fusionGlobalFPDim (C := C) k ≤ (1 + fusionFPDim k J) ^ 2) :
    IsLagrangianAlgebra k A ∧ IsIso (biprod.desc η[A] j) := by
  let := ha.splitMono_unit_simple hj hne
  let := SimpleClass.fintype k C
  have dim : fusionFPDim k ((𝟙_ C) ⊞ J) = 1 + fusionFPDim k J := by
    rw [fusionFPDim_bicone k (BinaryBiproduct.bicone (𝟙_ C) J) biprod.total, fusionFPDim_unit]
  have upper := ha.fpDim_sq_le nd
  have lower := fusionFPDim_le_of_splitMono k (biprod.desc η[A] j)
  rw [dim] at lower
  have pos := fusionFPDim_pos_of_nonzero k J (Simple.not_isZero J)
  have eq : 1 + fusionFPDim k J = fusionFPDim k A :=
    lower.antisymm (le_of_sq_le_sq (upper.trans large) (by linarith))
  exact ⟨⟨ha,upper.antisymm (eq ▸ large)⟩,
    isIso_of_splitMono_of_fusionFPDim k _ (dim.trans eq)⟩

end CatLib.IsConnectedEtaleAlgebraObject
