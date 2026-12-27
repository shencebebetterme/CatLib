/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:55:48 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.Reverse
public import CatLib.FusionCategory.SuperWitt.Decomposition
public import CatLib.FusionCategory.Dimension.CentralizerFormula

/-!
# Complementary slightly degenerate subcategories

Two commuting embeddings of slightly degenerate categories with
`2 FPdim(Z) ≤ FPdim(X) FPdim(Y)` exhibit the target as their product
over the common fermionic center. No identification of the two copies
of sVec in the target is needed as input.

Part of the construction of representatives in quantum-topology 4934c65,
R0765, copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory FusionImage ClosedSimpleClasses
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X Y : Model k}
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    (i : LinearBraidedEmbedding k X.C C) (j : LinearBraidedEmbedding k Y.C C)

local notation "A" => classes k i.F i.ff
local notation "B" => classes k j.F j.ff
local notation "U" => classes k (X.base.F ⋙ i.F) (X.base.ff.comp i.ff)
local notation "W" => centralizer (⊤ : ClosedSimpleClasses k C)

theorem centralizer_of_dimension
    (comm : ∀ V T, Centralizes (i.F.obj V) (j.F.obj T))
    (dim : fusionGlobalFPDim (C := C) k * 2 ≤
      fusionGlobalFPDim (C := X.C) k * fusionGlobalFPDim (C := Y.C) k) :
    (A).centralizer = B ∧ (A) ⊓ (W) = U := by
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype k X.C
  let := SimpleClass.fintype k Y.C
  let := SimpleClass.fintype k (SVec k)
  have le : B ≤ (A).centralizer := by
    rw [← property_le_iff]
    intro Z h
    obtain ⟨T,⟨e⟩⟩ := (FusionImage.property k j.F j.ff Z).mp h
    exact (centralizer_property k i.F i.ff Z).mpr fun V => (comm V T).of_mono_right e.inv
  have sub : (A) ⊓ (W) ≤ U := by
    rw [← property_le_iff]
    intro Z h
    rw [property_inf] at h
    obtain ⟨hz,ht⟩ := h
    change (W).property Z at ht
    rw [centralizer,centralizerClasses_property,property_top] at ht
    obtain ⟨V,⟨e⟩⟩ := (FusionImage.property k i.F i.ff Z).mp hz
    have tr := (X.base.transparent V).mpr fun T =>
      (i.centralizes V T).mp ((ht (i.F.obj T) trivial).symm.of_mono_right e.hom).symm
    obtain ⟨P,⟨f⟩⟩ := tr
    exact (FusionImage.property _ _ _ Z).mpr ⟨P,⟨i.F.mapIso f ≪≫ e⟩⟩
  have pos := (⊤ : ClosedSimpleClasses k C).fpDim_pos
  rw [fpDim_top] at pos
  have h : fusionGlobalFPDim (C := C) k * (U).fpDim ≤ (A).fpDim * (B).fpDim := by
    rw [FusionImage.fpDim, FusionImage.fpDim, FusionImage.fpDim, SVec.globalFPDim]
    exact dim
  have eq := (A).fpDim_mul_centralizer
  constructor
  · by_contra ne
    have t := mul_lt_mul_of_pos_left (strictMono_fpDim (lt_of_le_of_ne le (Ne.symm ne)))
      (A).fpDim_pos
    rw [eq] at t
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left
      (strictMono_fpDim.monotone sub) pos.le)) (h.trans_lt t)
  · by_contra ne
    have t := mul_lt_mul_of_pos_left (strictMono_fpDim (lt_of_le_of_ne sub ne)) pos
    rw [← eq] at t
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left
      (strictMono_fpDim.monotone le) (A).fpDim_pos.le)) (t.trans_le h)

/-- The bound forces both centralizer equalities and identifies the ambient
Müger center with the image of the specified fermionic center of `X`. -/
theorem exists_product_of_dimension
    (comm : ∀ V T, Centralizes (i.F.obj V) (j.F.obj T))
    (dim : fusionGlobalFPDim (C := C) k * 2 ≤
      fusionGlobalFPDim (C := X.C) k * fusionGlobalFPDim (C := Y.C) k) :
    ∃ s : SuperCenter k C, Nonempty (Product X Y ⟨C,s⟩) := by
  let := SimpleClass.fintype k C
  obtain ⟨a,b⟩ := centralizer_of_dimension i j comm dim
  have c := (centralizer_of_dimension j i (fun V T => (comm T V).symm)
    (dim.trans_eq (mul_comm ..))).1
  have le : W ≤ A := c ▸ centralizer_antitone (le_top (a := B))
  rw [inf_eq_right.mpr le] at b
  have e (T : C) : (X.base.F ⋙ i.F).essImage T ↔ ∀ V, Centralizes T V := by
    rw [← FusionImage.property k (X.base.F ⋙ i.F) (X.base.ff.comp i.ff), ← b, centralizer,
      centralizerClasses_property, property_top]
    exact ⟨fun h V => h V trivial, fun h V _ => h V⟩
  let s : SuperCenter k C :=
    { X.base.toLinearBraidedEmbedding.trans i with transparent := e }
  refine ⟨s,⟨⟨i,j,?_,fun V => (e _).mp ((X.base.F ⋙ i.F).obj_mem_essImage V)⟩⟩⟩
  intro T
  rw [← FusionImage.property k j.F j.ff, ← a, centralizer_property]

end CatLib.SuperWitt
