/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 20:45:13 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.SMatrix

public import CatLib.FusionCategory.Sphericalization.SignSector
public import CatLib.FusionCategory.Center.Trace

/-! # Twists and simultaneous translation of modular rows and columns -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory

section
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [IsFusionCategory k C] [BraidedCategory C]

/-- The balancing relation turns the S-entry weighted by the two twists
into the trace of the twist on the tensor product. -/
theorem twist_mul_sMatrix_over (r : RibbonStructure C) (i j : SimpleClass C) :
    twistScalar k r i * twistScalar k r j * r.sMatrix k i j =
      ribbonTrace k r (i.rep ⊗ j.rep) (r.θ.hom.app (i.rep ⊗ j.rep)) := by
  rw [r.tensor, ← twistScalar_smul_id k r i, ← twistScalar_smul_id k r j]
  simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    id_whiskerRight, whiskerLeft_id, Linear.comp_smul,
    Category.comp_id, smul_smul, map_smul, smul_eq_mul]
  rw [mul_comm (twistScalar k r i) (twistScalar k r j), r.sMatrix_apply k]
  rfl

end

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [BraidedCategory C]

/-- Closing the two braidings in opposite orders gives equal S-entries. -/
theorem sMatrix_swap (r : RibbonStructure C) (i j : SimpleClass C) :
    r.sMatrix ℂ i j = r.sMatrix ℂ j i :=
  r.sMatrix_comm ℂ i j

/-- The balancing relation turns the S-entry weighted by the two twists
into the trace of the twist on the tensor product. -/
theorem twist_mul_sMatrix (r : RibbonStructure C) (i j : SimpleClass C) :
    twistScalar ℂ r i * twistScalar ℂ r j * r.sMatrix ℂ i j =
      ribbonTrace ℂ r (i.rep ⊗ j.rep) (r.θ.hom.app (i.rep ⊗ j.rep)) :=
  twist_mul_sMatrix_over ℂ r i j

/-- Tensoring both labels with a self-inverse object preserves the
twist-weighted S-entry. -/
theorem twist_mul_sMatrix_orderTwo (r : RibbonStructure C) (J : C) (square : J ⊗ J ≅ 𝟙_ C)
    (i j : SimpleClass C) :
    let P := tensorSimplePerm J square
    twistScalar ℂ r (P i) * twistScalar ℂ r (P j) * r.sMatrix ℂ (P i) (P j) =
      twistScalar ℂ r i * twistScalar ℂ r j * r.sMatrix ℂ i j := by
  intro P
  rw [twist_mul_sMatrix,twist_mul_sMatrix]
  let mid : (J ⊗ i.rep) ⊗ J ⊗ j.rep ≅ (J ⊗ J) ⊗ i.rep ⊗ j.rep :=
    ⟨tensorμ _ _ _ _,tensorδ _ _ _ _,by simp,by simp⟩
  let e := (tensorSimplePermRep J square i ⊗ᵢ tensorSimplePermRep J square j) ≪≫ mid ≪≫
    whiskerRightIso square (i.rep ⊗ j.rep) ≪≫ λ_ (i.rep ⊗ j.rep)
  have eq : e.inv ≫ r.θ.hom.app _ ≫ e.hom = r.θ.hom.app _ := by
    have nat := r.θ.hom.naturality e.hom
    dsimp only [Functor.id_map] at nat
    rw [← nat,Iso.inv_hom_id_assoc]
  exact (congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm
    (eq ▸ r.trace_conjugate e (r.θ.hom.app _))).symm

end CatLib.FusionCenter
