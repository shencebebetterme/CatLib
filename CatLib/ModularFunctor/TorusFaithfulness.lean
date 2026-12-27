/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:44:35 +08:00
-/
module

public import CatLib.Modular.Group.CongruenceKernel
public import CatLib.Modular.ProjectiveCongruenceOver
public import CatLib.Modular.Data.ProjectiveRep
public import CatLib.Modular.VerlindeOver

/-! # Uniform detection thresholds for modular torus actions
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Matrix
open scoped Classical MatrixGroups
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C) (hm : r.IsModular k)

local notation "R" => ribbonProjectiveRepresentationOver k r hm

/-- The kernel of the torus action contains the centre when every simple
object is self-dual. -/
theorem ribbon_projective_center (hd : ∀ i : SimpleClass C, fusionDualClass k i = i)
    {g : SL(2,ℤ)} (hg : g ∈ Subgroup.center SL(2,ℤ)) : R g = 1 := by
  obtain ⟨z,hz,hg⟩ := SpecialLinearGroup.mem_center_iff.mp hg
  rw [Fintype.card_fin] at hz
  rcases sq_eq_one_iff.mp hz with rfl|rfl
  · have h : g = 1 := Subtype.ext (by simpa using hg.symm)
    rw [h,map_one]
  have h : g = ModularGroup.S * ModularGroup.S := by
    apply Subtype.ext
    rw [SpecialLinearGroup.coe_mul, ModularGroup.S_mul_S_eq]
    simpa using hg.symm
  rw [h,map_mul,ribbonProjectiveRepresentationOver_S,← map_mul]
  apply ModularData.mk_eq_one_of_coe_eq_smul_one
    (c := ∑ i : SimpleClass C, ribbonSimpleDimensionOver k r i ^ 2)
  change r.sMatrix k * r.sMatrix k = _
  ext i j
  rw [sMatrix_square_over k r hm,hd]
  by_cases h : i = j <;> simp [h]

/-- For each noncentral element of the modular group a threshold on the
twist level alone detects it in every modular category over the field. -/
theorem ribbon_projective_detects [CharZero k] {g : SL(2,ℤ)}
    (hg : g ∉ Subgroup.center SL(2,ℤ)) :
    ∃ B : ℕ, ∀ {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
      [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular k),
      B < ribbonTwistLevelOver k r → ribbonProjectiveRepresentationOver k r hm g ≠ 1 := by
  obtain ⟨B,hB⟩ := CongruenceProjection.exists_translation_bound hg
  refine ⟨B,?_⟩
  intro C _ _ _ _ r hm h
  refine hB _ ((ribbon_projective_gamma_le_ker_iff_over k r hm _).mpr dvd_rfl) ?_
  rw [projectiveTranslationOrder]
  exact h

end CatLib.FusionCenter
