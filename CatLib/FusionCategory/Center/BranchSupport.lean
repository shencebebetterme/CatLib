/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:50:02 +08:00
-/
module

public import CatLib.FusionCategory.Center.BranchGram
public import CatLib.FusionCategory.Dimension.LocalModules
public import CatLib.FusionCategory.LocalModuleModularity
public import CatLib.Modular.VerlindeOver

/-! # Unit row, dimension and support of the branching matrix -/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] (A : C) [MonObj A]
    (h : IsConnectedEtaleAlgebraObject ℂ A)

theorem branch_support (j : SimpleClass (LocalModules A)) :
    ∃ i : SimpleClass C, branchMatrix A i j ≠ 0 := by
  by_contra! z
  apply id_nonzero j.rep
  apply (forget A).map_injective
  rw [(forget A).map_id, (forget A).map_zero]
  apply hom_ext_from_simple ℂ
  intro i f
  have hf : f = 0 := by
    by_contra hn
    have pos : 0 < Module.finrank ℂ (i.rep ⟶ j.rep.obj.A) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f,hn⟩
    exact (Nat.cast_ne_zero (R := ℂ)).mpr pos.ne' (z i)
  simp [hf]

theorem branch_unit [DecidableEq (SimpleClass (LocalModules A))] (j : SimpleClass (LocalModules A)) :
    letI := braidedFusion ℂ A h
    branchMatrix A (fusionUnitClass ℂ) j =
      if fusionUnitClass ℂ = j then 1 else 0 := by
  let := h.1.1
  let := braidedFusion ℂ A h
  let := (braidedFusion ℂ A h).rigid
  have e := (Linear.homCongr ℂ (fusionUnitClassRepIso ℂ (C := C)) (Iso.refl j.rep.obj.A)).finrank_eq
  have f := (Linear.homCongr ℂ (fusionUnitClassRepIso ℂ (C := LocalModules A)) (Iso.refl j.rep)).finrank_eq
  dsimp only [branchMatrix, Matrix.of_apply]
  rw [e, ← (unitHomLinearEquiv ℂ A j.rep).finrank_eq, ← f, simpleClass_hom_finrank]
  simp

theorem branch_dimension [Fintype (SimpleClass C)] (r : RibbonStructure C) :
    letI := braidedFusion ℂ A h
    (r.sMatrix ℂ * branchMatrix A) (fusionUnitClass ℂ) (fusionUnitClass ℂ) =
      pivotalDimension ℂ r.toBraidingTwist.toPivotal A := by
  let := h.1.1
  let := braidedFusion ℂ A h
  let := (braidedFusion ℂ A h).rigid
  let e : (SimpleClass.rep (fusionUnitClass ℂ (C := LocalModules A))).obj.A ≅ A :=
    (forget A).mapIso (fusionUnitClassRepIso ℂ)
  rw [Matrix.mul_apply,pivotalDimension_sum_simples]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sMatrix_vacuum_over,mul_comm,← (Linear.homCongr ℂ (Iso.refl i.rep) e).finrank_eq]
  rfl

end CatLib.LocalModules
