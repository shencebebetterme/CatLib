/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:00:09 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Dimension.PerronField
public import CatLib.Classification.RankFour.CubicTrace
public import CatLib.Classification.RankFour.DimensionFieldDegrees
public import CatLib.Classification.RankFour.SphericalDescent
public import CatLib.FusionCategory.Sphericalization.SignedDimensionData

/-! # The ordinary and signed cubic rows of an actual rank-four fusion category -/
@[expose] public section
noncomputable section
open CategoryTheory IntermediateField CatLib.SelfDualSphericalization
open scoped IntermediateField Classical
namespace CatLib.RankFour

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)

/-- The Perron field of degree three has index one in both dimension
fields, since their degrees are multiples of three bounded by four. -/
theorem cubic_dimension_fields (rank : Fintype.card (SimpleClass C) = 4)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯ = 3) :
    let K := ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯
    adjoin ℚ (Set.range (fun i : SimpleClass C => (fusionFPDim ℂ i.rep : ℂ))) = K ∧
      signedDimensionField sd = K := by
  let K := ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯
  have close (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
      (inc : K ≤ L) (le : Module.finrank ℚ L ≤ 4) : L = K := by
    have dvd := finrank_dvd_of_le_right inc
    change Module.finrank ℚ K ∣ Module.finrank ℚ L at dvd
    have three : Module.finrank ℚ K = 3 := degree
    rw [three] at dvd
    exact (eq_of_le_of_finrank_le inc (by rw [three]; omega)).symm
  obtain ⟨fo, bo, inc⟩ := simplePerronField_bounds (C := C)
  obtain ⟨fs, bs⟩ := signedDimensionField_finite sd
  let := fo
  let := fs
  exact ⟨close _ inc ((bo.trans (Fintype.card_range_le _)).trans_eq rank),
    close _ (adjoin_simple_le_iff.mpr (perron_mem_signedDimensionField sd)) (bs.trans_eq rank)⟩

include hu in
/-- Both fields are the same cubic field, and both character rows come
from the category and its canonical sphericalization. -/
theorem cubic_dimension_rows_of_degree
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯=3) :
    let d (i : Fin 4) := (fusionFPDim ℂ (e i).rep:ℂ)
    let a (i : Fin 4) := positiveLiftDimension sd (e i)
    let O := Parameters.read (ordinaryTensor e)
    let S := Parameters.read (signedTensor sd e)
    let K := ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯
    O.IsCharacter d ∧ S.IsCharacter a ∧ adjoin ℚ (Set.range d)=K ∧ adjoin ℚ (Set.range a)=K ∧
      (∑ i,d i^2)≠0 ∧ (∑ i,a i^2)≠0 := by
  let D := dimensionCharacters sd
  let t := categoryTable ℂ e
  let O := Parameters.read (ordinaryTensor e)
  let S := Parameters.read (signedTensor sd e)
  let p (i : Fin 4) := D.ordinary (e i)
  let d (i : Fin 4) := (fusionFPDim ℂ (e i).rep:ℂ)
  let a (i : Fin 4) := positiveLiftDimension sd (e i)
  have op (i j l) : O.tensor i j l=(t i j l:ℤ) := congrFun (congrFun (congrFun (read_ordinaryTensor sd e hu) i) j) l
  have sp (i j l) : S.tensor i j l=signedCoefficient sd (e i) (e j) (e l) :=
    congrFun (congrFun (congrFun (read_signedTensor sd e hu) i) j) l
  have dim : t.DimensionCharacter p := by
    constructor
    · exact fun i => D.positive _
    · intro i j
      have v := D.ordinary_product (e i) (e j)
      rw [←e.sum_comp] at v
      exact v
  have vd (i) : (p i:ℂ) = d i := by
    change (p i:ℂ)=(fusionFPDim ℂ (e i).rep:ℂ)
    rw [←categoryTable_fpDim ℂ e]
    exact_mod_cast (dim.fpDim_eq i).symm
  have ordinary : O.IsCharacter d := by
    constructor
    · rw [←vd];change (D.ordinary (e 0):ℂ)=1;rw [hu,D.ordinary_unit,Complex.ofReal_one]
    · intro i j
      simp_rw [←vd,op]
      exact_mod_cast dim.map_mul i j
  have signed : S.IsCharacter a := by
    constructor
    · change positiveLiftDimension sd (e 0)=1
      rw [hu,positiveLiftDimension_unit]
    · intro i j
      have h := positiveLiftDimension_mul sd (e i) (e j)
      rw [←e.sum_comp] at h
      simp only [sp]
      exact h
  have hr : Fintype.card (SimpleClass C)=4 := by simpa using Fintype.card_congr e.symm
  have ofld : adjoin ℚ (Set.range d)=ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯ := by
    rw [show Set.range d = _ from e.surjective.range_comp (fun i => (fusionFPDim ℂ i.rep : ℂ))]
    exact (cubic_dimension_fields sd hr degree).1
  have sfld : adjoin ℚ (Set.range a)=ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯ := by
    rw [show Set.range a= _ from e.surjective.range_comp (positiveLiftDimension sd)]
    change signedDimensionField sd=_
    exact (cubic_dimension_fields sd hr degree).2
  refine ⟨ordinary,signed,ofld,sfld,?_,?_⟩
  · have pos := Finset.sum_pos (fun i (_ : i∈(Finset.univ:Finset (Fin 4))) => sq_pos_of_pos (dim.positive i)) Finset.univ_nonempty
    change (∑ i,d i^2) ≠ 0
    simp_rw [←vd]
    exact_mod_cast pos.ne'
  · let s (i : Fin 4) := D.signed (e i)
    have val (i) : (s i:ℂ)=a i := D.signed_eq _
    have pos := Finset.sum_pos' (fun i (_ : i∈(Finset.univ:Finset (Fin 4))) => sq_nonneg (s i))
      ⟨0,Finset.mem_univ _,sq_pos_of_ne_zero (D.signed_ne_zero _)⟩
    change (∑ i,a i^2) ≠ 0
    simp_rw [←val]
    exact_mod_cast pos.ne'

/-- A rational character with its cubic Frobenius trace identity. -/
def Parameters.HasCubicTraceRow (P : Parameters) (d : Fin 4 → ℂ) : Prop :=
  let K := adjoin ℚ (Set.range d)
  let x (i : Fin 4) : K := ⟨d i,subset_adjoin ℚ _ ⟨i,rfl⟩⟩
  ∃ r : Fin 4 → ℤ, P.IsCharacter r ∧ ∀ j,
    ((Algebra.trace ℚ K (x j / ∑ i,x i^2) : ℚ):ℂ) +
      (r j:ℂ)/(∑ i,(r i:ℂ)^2) = if j=0 then 1 else 0

include hu in
/-- Cubic field rows in the nonspherical specialization. -/
theorem cubic_dimension_rows (_none : ¬AdmitsSphericalStructure C)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯=3) :
    let d (i : Fin 4) := (fusionFPDim ℂ (e i).rep:ℂ)
    let a (i : Fin 4) := positiveLiftDimension sd (e i)
    let O := Parameters.read (ordinaryTensor e)
    let S := Parameters.read (signedTensor sd e)
    let K := ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯
    O.IsCharacter d ∧ S.IsCharacter a ∧ adjoin ℚ (Set.range d)=K ∧ adjoin ℚ (Set.range a)=K ∧
      (∑ i,d i^2)≠0 ∧ (∑ i,a i^2)≠0 :=
  cubic_dimension_rows_of_degree sd e hu degree

include hu in
/-- In the unbounded cubic case both actual multiplication tables satisfy
the rational-column trace identity of §8.1. -/
theorem cubic_category_trace (none : ¬AdmitsSphericalStructure C)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯=3) :
    (Parameters.read (ordinaryTensor e)).HasCubicTraceRow (fun i => (fusionFPDim ℂ (e i).rep:ℂ)) ∧
    (Parameters.read (signedTensor sd e)).HasCubicTraceRow (fun i => positiveLiftDimension sd (e i)) := by
  obtain ⟨c,s,cf,sf,cn,sn⟩ := cubic_dimension_rows sd e hu none degree
  exact ⟨Parameters.cubic_trace_formula _ c (cf ▸ degree) cn, Parameters.cubic_trace_formula _ s (sf ▸ degree) sn⟩

end CatLib.RankFour
