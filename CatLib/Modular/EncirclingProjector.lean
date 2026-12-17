/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 16:53:19 +08:00
-/
module

public import CatLib.Modular.OrientedHopfLink
import CatLib.CategoryTheory.Abelian.SimpleComponents

/-! # The two-strand projector (BK 3.1.11)

A dimension-weighted loop picks out the copies of the unit. A cup
identifies these copies in X ⊗ Y* with the space of maps Y ⟶ X.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)] (r : RibbonStructure C)
  (hm : r.IsModular k)
local notation "L" => SimpleClass C
local notation "d" => ribbonSimpleDimensionOver k r
local notation "D" => ∑ a : L, d a ^ 2
local notation "w" => weightedEncircling k r (ribbonSimpleDimensionOver k r)
local notation "u" => fusionUnitClass (C := C) k
local notation "p" => r.toBraidingTwist.toPivotal

omit [IsAlgClosed k] [BraidedCategory C] [Fintype L] in
private theorem factor_through_cup {X Y : C} (a : (u).rep ⟶ X ⊗ (Yᘁ : C)) :
    ∃ f : Y ⟶ X, a = (fusionUnitClassRepIso k).hom ≫ η_ Y (Yᘁ) ≫ f ▷ (Yᘁ : C) := by
  let e := fusionUnitClassRepIso (C := C) k
  let E := tensorRightHomEquiv (𝟙_ C) Y (Yᘁ : C) X
  refine ⟨(λ_ Y).inv ≫ E.symm (e.inv ≫ a), ?_⟩
  apply (cancel_epi e.inv).mp
  rw [Iso.inv_hom_id_assoc]
  apply E.symm.injective
  rw [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight, Iso.hom_inv_id_assoc]

omit [IsAlgClosed k] [Fintype L] in
/-- A cup followed by the pivotal cap is multiplication by the ribbon dimension. -/
theorem simple_cup_cap (i : L) :
    η_ i.rep (i.repᘁ) ≫ pivotalCap p i.rep = d i • 𝟙 (𝟙_ C) := by
  have eq := (TensorCategory.unitEndEquiv C k).apply_symm_apply ((p).dim i.rep)
  change algebraMap k (End (𝟙_ C)) (d i) = (p).dim i.rep at eq
  rw [Algebra.algebraMap_eq_smul_one] at eq
  exact (congrArg End.asHom eq).symm

include hm

/-- Oppositely oriented simple strands with distinct labels are annihilated. -/
theorem dimension_encircling_pair_ne (i j : L) (ne : i ≠ j) :
    w (i.rep ⊗ (j.repᘁ : C)) = 0 := by
  apply hom_ext_from_simple k
  intro a f
  rw [weightedEncircling_naturality, dimension_encircling k r hm, comp_zero]
  split
  · subst a
    obtain ⟨b, rfl⟩ := factor_through_cup k f
    have hb : b = 0 := by
      by_contra nz
      have : IsIso b := (isIso_iff_nonzero b).mpr nz
      exact ne (by simpa using SimpleClass.of_eq_iff.mpr ⟨(asIso b).symm⟩)
    simp [hb]
  · exact zero_comp

/-- On equal labels the two-strand loop is the cap-cup projector scaled
by the global dimension. The denominator is the trace of the simple. -/
theorem dimension_encircling_pair (i : L) :
    w (i.rep ⊗ (i.repᘁ : C)) =
      (D / d i) • (pivotalCap p i.rep ≫ η_ i.rep (i.repᘁ)) := by
  apply hom_ext_from_simple k
  intro a f
  rw [weightedEncircling_naturality, dimension_encircling k r hm, Linear.comp_smul]
  split
  · subst a
    obtain ⟨b, rfl⟩ := factor_through_cup k f
    obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k b
    rw [← hc, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.comp_smul,
      Category.comp_id, Linear.comp_smul, Linear.smul_comp, Category.id_comp,
      Linear.smul_comp, Category.assoc, ← Category.assoc (η_ _ _), simple_cup_cap k r i,
      Linear.smul_comp, Category.id_comp, Linear.comp_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    field_simp [ribbonSimpleDimensionOver_ne_zero k r i]
  · rename_i ne
    have hb : f ≫ pivotalCap p i.rep = 0 := by
      by_contra nz
      let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
      have : IsIso (f ≫ pivotalCap p i.rep) := (isIso_iff_nonzero _).mpr nz
      exact ne (by simpa [fusionUnitClass] using
        SimpleClass.of_eq_iff.mpr ⟨asIso (f ≫ pivotalCap p i.rep)⟩)
    rw [← Category.assoc, hb, zero_comp, zero_comp, smul_zero]

end CatLib.FusionCenter
