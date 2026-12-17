/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:33:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ColorSpectrum
public import CatLib.FusionCategory.Frobenius.IndBimoduleAction

/-! # Color dilations on the ind-algebra of braid coinvariants

The homogeneous finite columns form a jointly epic family. Checking on
pairs of these columns proves multiplicativity without splitting tensors
of invariants into products of invariant vectors.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid
open CategoryTheory MonoidalCategory Limits BraidCoinvariants BraidCoinvariants.IndAlgebra
open scoped Classical IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] {C : Type} [SmallCategory C]
    [FusionCategory ℂ C] [BraidedCategory C] (F : I → C) [HasBiproduct F]
local notation "Q" => (⨁ F)
local notation "B" => total (⨁ F)
local notation "J" => Ind.yoneda (C := C)

theorem HasContent.product {U V : C} {c d : I → ℕ} {x : ColumnModule Q U} {y : ColumnModule Q V}
    (hx : HasContent F c x) (hy : HasContent F d y) :
    HasContent F (c+d) (columnProduct Q U V x y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  refine ⟨(a ⊗ₘ b) ≫ gradedMul F c d, ?_⟩
  rw [columnProduct_of]
  apply of_eq_of_cast Q (weight_add c d).symm
  simp only [Category.assoc, gradedMul_includeGrade, tensorHom_comp_tensorHom_assoc]

namespace Dilation

def scale (i : I) : B ⟶ B :=
  Sigma.desc fun n => ∑ c ∈ contents I n, (2 : ℂ) ^ c i •
    ((J).map (projector F n c) ≫ IndAlgebra.incl Q n)

theorem scale_column (i : I) {U : C} {c : I → ℕ} {x : ColumnModule Q U}
    (hx : HasContent F c x) :
    columnsEquiv Q U x ≫ scale F i = (2 : ℂ) ^ c i • columnsEquiv Q U x := by
  obtain ⟨b,rfl⟩ := hx
  have hc : c ∈ contents I (weight c) :=
    Finset.mem_image.mpr ⟨representative c, Finset.mem_univ _, content_representative c⟩
  rw [columnsEquiv_of, Category.assoc, scale, IndAlgebra.incl, Sigma.ι_comp_desc,
    Preadditive.comp_sum, Finset.sum_eq_single_of_mem c hc]
  · rw [Linear.comp_smul, ← Category.assoc, ← Functor.map_comp, Category.assoc,
      show projector F (weight c) c = toPiece F _ c ≫ fromPiece F _ c from (image.fac _).symm,
      includeGrade, fromPiece_toPiece_assoc]
  · intro d _ hd
    rw [Linear.comp_smul, ← Category.assoc, ← Functor.map_comp, Category.assoc,
      show projector F (weight c) d = toPiece F _ d ≫ fromPiece F _ d from (image.fac _).symm,
      includeGrade, fromPiece_toPiece_ne_assoc F _ hd.symm, zero_comp, comp_zero,
      Functor.map_zero, zero_comp, smul_zero]

theorem scale_unit (i : I) : MonObj.one (X := B) ≫ scale F i = MonObj.one := by
  have h := scale_column F i (content_one F)
  rw [columnsEquiv_one, Pi.zero_apply, pow_zero, one_smul] at h
  exact h

abbrev Points := Σ U : C, Σ c : I → ℕ, {x : ColumnModule Q U // HasContent F c x}

abbrev point (x : Points F) : (J).obj x.1 ⟶ B := columnsEquiv Q x.1 x.2.2.val

theorem joint_points : Joint (A := fun x : Points F => x.1) (point F) := by
  intro Y f g h
  apply joint Q
  intro n
  have e : IndAlgebra.incl Q n =
      columnsEquiv Q _ (DirectSum.of (columns Q (obj Q n)) n (𝟙 _)) := by
    rw [columnsEquiv_of, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [e, sum_columns F, map_sum, Preadditive.sum_comp, Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro c _
  exact h ⟨_,c.val,_,hasContent_projector F c.property (𝟙 (obj Q n))⟩

theorem scale_mul (i : I) :
    (scale F i ⊗ₘ scale F i) ≫ MonObj.mul (X := B) = MonObj.mul ≫ scale F i := by
  refine Joint.pairs (joint_points F) (joint_points F) _ _ ?_
  rintro ⟨U,c,x,hx⟩ ⟨V,d,y,hy⟩
  change IndTensor.pair (columnsEquiv Q U x) (columnsEquiv Q V y) ≫
    IndTensor.push (scale F i) (scale F i) ≫ productMap Q =
    IndTensor.pair (columnsEquiv Q U x) (columnsEquiv Q V y) ≫ productMap Q ≫ scale F i
  rw [IndTensor.pair_push_assoc, scale_column F i hx, scale_column F i hy,
    IndTensor.pair_smul_left, IndTensor.pair_smul_right, Linear.smul_comp, Linear.smul_comp,
    ← Category.assoc, ← columnsEquiv_product, scale_column F i (hx.product F hy),
    Pi.add_apply, pow_add, mul_smul]

end Dilation
end CatLib.Frobenius.ColoredBraid
