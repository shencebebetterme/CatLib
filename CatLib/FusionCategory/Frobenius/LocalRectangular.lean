/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:36:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalDivisibility
public import CatLib.FusionCategory.Dimension.BlockNonvanishing

/-! # Cyclic invariance of FP dimension for rectangular products

Compare the dimension of J ⊗ - ⊗ K with the regular dimension of the
opposite diagonal at a maximizing simple label. The comparison in both
directions gives (9.2) without matrix spectra, also for pairs that are
neither simple nor dual.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Local
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction FusionCenter
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096


theorem dim_le_of_intertwiner {C D : Type*} [Category* C] [Category* D]
    [FusionCategory ℂ C] [FusionCategory ℂ D] (F : C ⥤ D) [F.Additive]
    (L : C) (T : D) (unit : F.obj (𝟙_ C) ≅ T)
    (comm : ∀ X, F.obj (L ⊗ X) ≅ T ⊗ F.obj X) :
    fusionFPDim ℂ T ≤ fusionFPDim ℂ L := by
  let := SimpleClass.fintype ℂ C
  let : Nonempty (SimpleClass C) := ⟨fusionUnitClass ℂ⟩
  let d := fusionFPDim (C := C) ℂ
  let t := fun X => fusionFPDim ℂ (F.obj X)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i : SimpleClass C => t i.rep / d i.rep) Finset.univ_nonempty
  let c := t i.rep / d i.rep
  have bound (X : C) : fusionFPDim ℂ (F.obj X) ≤ c * fusionFPDim ℂ X := by
    obtain ⟨n,v,⟨e⟩⟩ := FusionCenter.exists_rep_decomposition ℂ X
    rw [fusionFPDim_of_decomposition ℂ (F.mapIso e ≪≫ F.mapBiproduct _),
      fusionFPDim_of_decomposition ℂ e,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (div_le_iff₀ (fusionFPDim_rep_pos ℂ (v j))).mp
      (hi (v j) (Finset.mem_univ _))
  have h := bound (𝟙_ C)
  rw [fusionFPDim_iso ℂ unit, fusionFPDim_unit, mul_one] at h
  by_cases pos : 0 < fusionFPDim ℂ T
  · have hc := pos.trans_le h
    have eq : fusionFPDim ℂ (F.obj i.rep) = c * fusionFPDim ℂ i.rep :=
      (div_mul_cancel₀ _ (fusionFPDim_rep_pos ℂ i).ne').symm
    have a := bound (L ⊗ i.rep)
    rw [fusionFPDim_iso ℂ (comm i.rep),fusionFPDim_tensor,fusionFPDim_tensor,eq,
      mul_left_comm c] at a
    exact le_of_mul_le_mul_right a (mul_pos hc (fusionFPDim_rep_pos ℂ i))
  exact (not_lt.mp pos).trans ((regular_vector C).nonneg (IsMultifusionCategory.semisimple (k := ℂ) L))

open BlockMorita
attribute [local instance] blockFusion
variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
  {U V : A} [Simple U] [Simple V] {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)}
  (J : Block u v) (K : Block v u)

def sandwich : Block v v ⥤ Block u u :=
  (block u u).lift ((block v v).ι ⋙ tensorLeft J.obj ⋙ tensorRight K.obj)
    fun X => (blockTensor u u (blockTensor u v J X) K).property

instance : (sandwich J K).Additive where
  map_add := by
    intro X Y f g
    apply (block u u).hom_ext
    exact ((block v v).ι ⋙ tensorLeft J.obj ⋙ tensorRight K.obj).map_add

theorem rectangular_le :
    fusionFPDim ℂ (blockTensor u u J K) ≤ fusionFPDim ℂ (blockTensor v v K J) := by
  apply dim_le_of_intertwiner (sandwich J K)
  · exact (block u u).isoMk (whiskerRightIso (columnIso v ⟨J.obj,J.property.2⟩) K.obj)
  intro X
  apply (block u u).isoMk
  change (J.obj ⊗ ((K.obj ⊗ J.obj) ⊗ X.obj)) ⊗ K.obj ≅
    (J.obj ⊗ K.obj) ⊗ ((J.obj ⊗ X.obj) ⊗ K.obj)
  exact whiskerRightIso (whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm) _ ≪≫ α_ _ _ _

/-- Equation (9.2), middle equality, with arbitrary rectangular factors. -/
theorem rectangular_fpDim :
    fusionFPDim ℂ (blockTensor u u J K) = fusionFPDim ℂ (blockTensor v v K J) :=
  le_antisymm (rectangular_le J K) (rectangular_le K J)

end CatLib.Frobenius.Local
