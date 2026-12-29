/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:36:52 +08:00
-/
module

public import CatLib.Models.SlTwo.LevelFour.Parameters
public import CatLib.Models.SlTwo.ModuleGraphs
public import CatLib.Models.SlTwo.Hecke
public import CatLib.FusionCategory.FusionChannels.LineTrees
public import CatLib.FusionCategory.Dimension.GaloisRibbon
public import CatLib.NumberTheory.PrimitiveAutomorphism

/-!
# The two spinors in the recoupling category and its Galois conjugates

Projection onto a nonvacuum channel recovers the first coefficient of the
bracket. At level four the weight-two channel occurs in both spinor squares.
The corresponding exchange scalars differ by a sign. Changing the scalar
action preserves the actual tensor product and conjugates the parameters.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open CategoryTheory MonoidalCategory FusionCenter Racah
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

/-- In the recoupling model, the bracket coefficient is the exchange
eigenvalue on any nonvacuum output of the square. -/
theorem RecouplingData.bracket_of_channel {k : ℕ} (D : RecouplingData k)
    (i j : Weight k) (hj : j ≠ 0) (h : (channels k).allows i i j)
    [ExactPairing (D.line i) (D.line i)] {a : ℂ}
    (b : (β_ (D.line i) (D.line i)).hom = a • 𝟙 _ +
      a⁻¹ • (ε_ (D.line i) (D.line i) ≫ η_ (D.line i) (D.line i))) :
    a = crossing k i i j := by
  let π : D.line i ⊗ D.line i ⟶ D.line j := (channels k).lineProj i i j
  have ne : π ≠ 0 := by
    intro z
    have a : (channels k).lineIncl (k := ℂ) i i j ≫ π = 𝟙 _ :=
      ((channels k).lineIncl_proj _ _ _).trans (ite_eq_left h)
    rw [z,Limits.comp_zero] at a
    exact id_nonzero (D.line j) a.symm
  have vanish : η_ (D.line i) (D.line i) ≫ π = 0 :=
    D.generators.orthogonal (Ne.symm hj) _
  have ev : (β_ (D.line i) (D.line i)).hom ≫ π = crossing k i i j • π :=
    (channels k).crossing_lineProj (channels_symmetric k) (crossing k) i i j
  rw [b,Preadditive.add_comp,Linear.smul_comp,Category.id_comp,Linear.smul_comp,
    Category.assoc,vanish,Limits.comp_zero,smul_zero,add_zero] at ev
  exact smul_left_injective ℂ ne ev

namespace LevelFour
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Weight 4 ≃ SimpleClass C) (he : categoryTable ℂ e = table 4)

include he in
theorem conjugate_rule (σ : ℂ ≃+* ℂ) :
    letI := FusionCategory.conjugate (C := C) σ
    categoryTable ℂ e = table 4 :=
  (conjugate_categoryTable σ e).trans he

theorem loop_conjugate (σ : ℂ ≃+* ℂ) :
    let a := loop e he
    let h := conjugate_rule e he σ
    letI := FusionCategory.conjugate (C := C) σ
    loop e h = σ a := by
  let p := pairing e he
  have eq := conjugate_unit_scalar σ (End.of (p.coevaluation' ≫ p.evaluation'))
  have h := conjugate_rule e he σ
  let := FusionCategory.conjugate (C := C) σ
  exact (loop_eq e h (Iso.refl _) p).trans eq

theorem bracket_conjugate [BraidedCategory C] (σ : ℂ ≃+* ℂ) :
    let a := bracket e he
    let h := conjugate_rule e he σ
    letI := FusionCategory.conjugate (C := C) σ
    bracket e h = σ a := by
  let := pairing e he
  have b := ArtinBraid.Kauffman.conjugate_bracket σ (bracket_crossing e he)
  have h := conjugate_rule e he σ
  let := FusionCategory.conjugate (C := C) σ
  exact bracket_eq e h (Iso.refl (e 1).rep) b

variable (M : RecouplingData 4)

/-- The original tensor product of affine sl₂ has negative loop. -/
theorem recoupling_loop :
    loop M.labels M.categoryTable_eq = -(Real.sqrt 3 : ℂ) := by
  rw [loop_eq M.labels M.categoryTable_eq (SimpleClass.repOfIso (M.line 1)).symm
      (M.spinHalfPairing (by decide)),pairingTrace_eq_iff]
  have b := M.spinHalf_loop (by decide)
  change _ = -(fusionFPDim ℂ (M.line 1) : ℂ) • 𝟙 _ at b
  rwa [M.line_fpDim,SU2.Four.fundamental] at b

private theorem bracket_of_line (g : Weight 4 ≃ SimpleClass M.Category)
    (hg : categoryTable ℂ g = table 4) (i : Weight 4) (u : M.line i ≅ (g 1).rep)
    (h : (channels 4).allows i i 2) : bracket g hg = crossing 4 i i 2 := by
  let := pairing g hg
  let := exactPairingCongr u u
  obtain ⟨a,_,_,b⟩ := fundamental_bracket g hg (by decide) u
  exact (bracket_eq g hg u b).trans (M.bracket_of_channel i 2 (by decide) h b)

/-- The fundamental exchange eigenvalue is exp(πi/12). -/
theorem recoupling_bracket :
    bracket M.labels M.categoryTable_eq = phase 4 2 := by
  rw [bracket_of_line M M.labels M.categoryTable_eq 1 (SimpleClass.repOfIso (M.line 1)).symm
      (by decide)]
  exact fundamental_crossing (k := 4) (by decide) 2 (by decide)

/-- Interchanging the spinors changes the exchange eigenvalue by a sign. -/
theorem recoupling_bracket_swap :
    bracket (swap.trans M.labels) (swap_rule M.labels M.categoryTable_eq) = -phase 4 2 := by
  have sign : phase 4 24 = -1 := by
    rw [phase,show Real.pi * Complex.I * 24 / (4 * ((4 : ℕ) + 2) : ℂ) =
      Real.pi * Complex.I by push_cast; ring,Complex.exp_pi_mul_I]
  rw [bracket_of_line M _ (swap_rule M.labels M.categoryTable_eq) 3
      (SimpleClass.repOfIso (M.line 3)).symm (by decide), crossing_eq_phase (by decide)]
  norm_num [cas]
  rw [show (-22 : ℂ) = 2 + -24 by ring,phase_add,phase_neg,sign]
  simp

end LevelFour
end CatLib.SlTwo
