/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:36:14 +08:00
-/
module

public import CatLib.Classification.RankFive.PathDegree

/-! # Nonunit dimensions in perfect rank five

Palcoux, *Grothendieck rings of complex fusion categories, rank 5*,
§11, Lemma 11.1 (pp. 20–21). The small case identifies the entire
fusion rule and its intrinsic field degree. The bounds in all the
other degrees are independent of a choice of pivotal structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory FusionTable
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "o" => fusionUnitClass (C := C) ℂ
set_option quotPrecheck false
local notation "d" => (fun i : SimpleClass C => fusionFPDim ℂ i.rep)

open IntrinsicSphericalization Finset
variable (rank : Fintype.card (SimpleClass C) = 5) (perfect : Subsingleton (Skeleton C)ˣ)
include rank perfect

/-- An object of dimension at most two in the irrational case
forces the even SU(2) level-nine table and field degree five. -/
theorem perfect_small (irr : 2 ≤ Module.finrank ℚ (dimensionField C))
    (i : I) (hi : i ≠ o) (small : d i ≤ 2) :
    Relabels (categoryRule ℂ C) (table .adjointSU2Level9) ∧
      Module.finrank ℚ (dimensionField C) = 5 := by
  have mem := mem_erase.mpr ⟨hi,mem_univ i⟩
  obtain ⟨x,hx,le⟩ := exists_min_image (univ.erase o) d ⟨i,mem⟩
  have nx := (mem_erase.mp hx).1
  have ne : d x ≠ 2 := by
    intro e
    exact perfect_irrational_of_degree rank perfect irr x nx ⟨2,by simpa using e.symm⟩
  obtain ⟨e,_,h⟩ := SmallGenerator.path_table rank perfect nx
    (lt_of_le_of_ne ((le i mem).trans small) ne)
    (fun j hj => le j (mem_erase.mpr ⟨hj,mem_univ _⟩))
  exact ⟨h ▸ (categoryTable_relabels ℂ e).symm,SmallGenerator.path_degree_five e h⟩

variable (deg : 2 ≤ Module.finrank ℚ (dimensionField C) ∧
    Module.finrank ℚ (dimensionField C) < 5)
include deg

/-- Degree two, three or four forces every nonunit dimension above two. -/
theorem perfect_gt_two (i : I) (hi : i ≠ o) : 2 < fusionFPDim ℂ i.rep := by
  by_contra! small
  exact deg.2.ne (perfect_small rank perfect deg.1 i hi small).2

/-- The four nonunits then contribute more than sixteen to the global dimension. -/
theorem perfect_large : 17 < fusionGlobalFPDim (C := C) ℂ := by
  let s := univ.erase o
  have four : s.card = 4 := by simp [s,card_erase_of_mem,rank]
  have ne : s.Nonempty := card_pos.mp (by omega)
  have bound : ∑ _i ∈ s, (4 : ℝ) < ∑ i ∈ s, fusionFPDim ℂ i.rep ^ 2 := by
    apply sum_lt_sum_of_nonempty ne
    intro i hi
    nlinarith [perfect_gt_two rank perfect deg i (mem_erase.mp hi).1]
  rw [sum_const,four] at bound
  rw [fusionGlobalFPDim_eq_sum,← add_sum_erase _ _ (mem_univ o),
    fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit]
  change (17 : ℝ) < 1 ^ 2 + ∑ i ∈ s, fusionFPDim ℂ i.rep ^ 2
  norm_num at bound
  linarith only [bound]

end CatLib.RankFive
