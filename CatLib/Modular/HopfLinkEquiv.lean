/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 16:43:58 +08:00
-/
module

public import CatLib.Modular.DatumOfRibbon
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # The Hopf-link characters split the scalar-extended fusion algebra -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Module TensorProduct Matrix
open scoped TensorProduct Matrix Classical
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
  (r : RibbonStructure C)
local notation "L" => SimpleClass C
local notation "S" => r.sMatrix k
local notation "d" => ribbonSimpleDimensionOver k r

/-- Extend the categorical ring characters from integral virtual objects to the field. -/
def hopfLinkScalarExtension : k ⊗[ℤ] GrothendieckRing C →ₐ[k] (L → k) :=
  Algebra.TensorProduct.lift (Algebra.ofId k _) (normalizedRowMap k r).toIntAlgHom
    (fun _ _ => Commute.all _ _)

/-- Invertibility of the S-matrix gives every prescribed function of the label. -/
theorem hopfLinkScalarExtension_surjective (hm : r.IsModular k) :
    Function.Surjective (hopfLinkScalarExtension k r) := by
  intro f
  obtain ⟨w, hw⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (isUnit_sMatrix_over k r hm)
    (fun j => f j * d j)
  refine ⟨∑ i, w i ⊗ₜ[ℤ] GrothendieckRing.of i.rep, ?_⟩
  ext j
  rw [map_sum, Finset.sum_apply]
  change ∑ i, w i * normalizedRowMap k r (GrothendieckRing.of i.rep) j = f j
  have h (i : L) : w i * normalizedRowMap k r (GrothendieckRing.of i.rep) j =
      (S j i * w i) / d j := by
    rw [normalizedRowMap_simple, sMatrix_vacuum_over, r.sMatrix_comm k i j]
    ring
  simp_rw [h]
  rw [← Finset.sum_div, div_eq_iff (ribbonSimpleDimensionOver_ne_zero k r j)]
  exact congrFun hw j

/-- The fusion algebra is the product of one copy of the field per simple label (BK 3.1.12).
In the book's loop orientation, coordinate `j` uses CatLib's Hopf-link character at `j*`. -/
def hopfLinkEquiv (hm : r.IsModular k) :
    k ⊗[ℤ] GrothendieckRing C ≃ₐ[k] (L → k) := by
  let b := (simpleBasis (C := C) k).baseChange k
  let : FiniteDimensional k (k ⊗[ℤ] GrothendieckRing C) := Module.Finite.of_basis b
  have dim : finrank k (k ⊗[ℤ] GrothendieckRing C) = finrank k (L → k) := by
    rw [finrank_eq_card_basis b, Module.finrank_fintype_fun_eq_card]
  have onto := hopfLinkScalarExtension_surjective k r hm
  let e := AlgEquiv.ofBijective (hopfLinkScalarExtension k r)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr onto, onto⟩
  let dual := (fusionDualClass_involutive (C := C) k).toPerm
  exact e.trans (AlgEquiv.piCongrLeft' k (fun _ : L => k) dual)

/-- Evaluation on a pure tensor is the scalar times the indicated categorical character. -/
@[simp] theorem hopfLinkEquiv_tmul (hm : r.IsModular k) (a : k)
    (x : GrothendieckRing C) (j : L) :
    hopfLinkEquiv k r hm (a ⊗ₜ[ℤ] x) j =
      a * hopfLinkCharacterOver k r (fusionDualClass k j) x := by rfl

/-- The coordinate of a simple class is its Hopf-link entry divided by the dimension
of the strand carrying the loop. The dimension is unchanged by duality. -/
theorem hopfLinkEquiv_simple (hm : r.IsModular k) (i j : L) :
    hopfLinkEquiv k r hm (1 ⊗ₜ[ℤ] GrothendieckRing.of i.rep) j =
      S (fusionDualClass k j) i / d j := by
  rw [hopfLinkEquiv_tmul, one_mul, hopfLinkCharacter_simple_over,
    ribbonTrace_id_eq_ribbonSimpleDimensionOver, ribbonSimpleDimension_dual_over]

end CatLib.FusionCenter
