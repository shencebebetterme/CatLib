/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:26:38 +08:00
-/
module

public import CatLib.FusionCategory.Braid.PositiveLink

/-! # Large symmetric minors of the S-matrix -/

@[expose] public section
noncomputable section
namespace CatLib.Metaplectic
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
local notation "L" => SimpleClass C
local notation "d" => (fun i : L => fusionFPDim ℂ (SimpleClass.rep i))

open FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Pairwise centralizing simple objects generate a symmetric fusion
subcategory, with dimension bounded below by the sum of their squares. -/
theorem symmetric_family {ι : Type*} [Fintype ι] (a : ι ↪ L)
    (comm : ∀ i j, Centralizes (a i).rep (a j).rep) [Fintype (SimpleClass C)] :
    ∃ S : ClosedSimpleClasses ℂ C, S ≤ S.centralizer ∧
      (∑ i, d (a i) ^ 2) ≤ S.fpDim := by
  let P : ObjectProperty C := fun X => ∃ i, X = (a i).rep
  let D := tensorSerreClosure P
  let hD : IsTensorSubcategory D := tensorSerreClosure_isTensor _
  let S := hD.simpleClasses (k := ℂ)
  have eq : S.property = D := hD.simpleClasses_property
  have mem (i) : S.mem (a i) :=
    (S.simple_rep _).mp (eq ▸ (show D (a i).rep from fun _ _ _ h => h _ ⟨i,rfl⟩))
  refine ⟨S,?_,?_⟩
  · apply (ClosedSimpleClasses.property_le_iff ..).mp
    rw [ClosedSimpleClasses.centralizer,centralizerClasses_property,eq,
      show braidedCentralizer D = _ from braidedCentralizer_tensorSerreClosure (k := ℂ) P]
    let T := centralizerClasses ℂ P
    rw [←centralizerClasses_property ℂ P]
    intro X hx
    apply hx T.property T.isTensor (T.isTensor.serre ℂ)
    rintro _ ⟨i,rfl⟩
    apply (T.simple_rep _).mpr
    change ∀ Y, P Y → Centralizes _ _
    rintro _ ⟨j,rfl⟩
    exact comm i j
  · rw [S.fpDim_eq_sum,←Finset.sum_map (f := fun l => d l ^ 2) _ a]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro l hl
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem i⟩
    · exact fun _ _ _ => sq_nonneg _

/-- A principal submatrix of the positive S-matrix equal to the outer
product of the corresponding dimensions yields a symmetric subcategory.
The selected rows need not be closed under fusion. -/
theorem symmetric_minor {r : RibbonStructure C} (pr : PositiveRibbon r)
    {ι : Type*} [Fintype ι] (a : ι ↪ L)
    (links : ∀ i j, r.sMatrix ℂ (a i) (a j) = (d (a i) : ℂ) * d (a j))
    [Fintype (SimpleClass C)] :
    ∃ S : ClosedSimpleClasses ℂ C, S ≤ S.centralizer ∧
      (∑ i, d (a i) ^ 2) ≤ S.fpDim := by
  exact symmetric_family a fun i j => pr.centralizes_of_link _ _ (links i j)

theorem groupTheoretical_of_minor {r : RibbonStructure C} (pr : PositiveRibbon r)
    (nd : IsMugerNondegenerate C) (int : IsIntegralFusion (C := C) ℂ)
    {ι : Type*} [Fintype ι] (a : ι ↪ L)
    (links : ∀ i j, r.sMatrix ℂ (a i) (a j) = (d (a i) : ℂ) * d (a j))
    (size : fusionGlobalFPDim (C := C) ℂ ≤ 2 * (∑ i, d (a i) ^ 2) ^ 2) :
    IsGroupTheoreticalFusion ℂ C := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨S,sym,le⟩ := symmetric_minor pr a links
  exact ClosedSimpleClasses.groupTheoretical_of_large_symmetric nd int sym
    (size.trans (by gcongr))

end CatLib.Metaplectic
