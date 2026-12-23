/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 00:28:42 +08:00
-/
module

public import CatLib.FusionCategory.Grading.NilpotentOrder
public import CatLib.FusionCategory.Grading.GeneratedIndex
public import CatLib.FusionCategory.Grading.UniversalInclusion
public import CatLib.FusionRing.Grading.FirstOccurrence

/-! # Detecting tensor generators by bounded powers and by maximal subcategories -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]
local notation "B" => fusionBasedRingData (C := C) k

omit [Fintype (SimpleClass C)] in
theorem simpleTensorOrder_eq_two_iff (X : C) [Simple X] :
    simpleTensorOrder k X = 2 ↔ ¬ Nonempty (X ≅ 𝟙_ C) ∧ Nonempty (Xᘁ ≅ X) := by
  refine ⟨fun h => ⟨fun e => ?_,?_⟩,fun ⟨ne,sd⟩ => simpleTensorOrder_two_of_selfDual k X ne sd.some⟩
  · exact (by decide : (1 : ℕ) ≠ 2) ((simpleTensorOrder_eq_one_iff k X).mpr e |>.symm.trans h)
  have p := (simpleTensorOrder_spec k X).1.2
  rw [h] at p
  obtain ⟨f,hf⟩ := p
  let E := tensorLeftHomEquiv (𝟙_ C) X (Xᘁ) (X ⊗ 𝟙_ C)
  let g := E.symm f
  have ng : g ≠ 0 := by
    intro z
    apply hf
    change f = (0 : 𝟙_ C ⟶ X ⊗ X ⊗ 𝟙_ C)
    rw [← E.apply_symm_apply f,show E.symm f = 0 from z]
    simp [E,tensorLeftHomEquiv]
  let := simple_rightDual k X
  let : Simple (Xᘁ ⊗ 𝟙_ C) := Simple.of_iso (ρ_ _)
  let : Simple (X ⊗ 𝟙_ C) := Simple.of_iso (ρ_ _)
  let := isIso_of_hom_simple ng
  exact ⟨(ρ_ (Xᘁ)).symm ≪≫ asIso g ≪≫ ρ_ X⟩

theorem fusionObjectClass_ne_zero (X : C) (nz : ¬ IsZero X) : fusionObjectClass k X ≠ 0 := by
  have p := fusionFPDim_pos_of_nonzero k X nz
  rw [fusionFPDim_eq_basedRing] at p
  intro z
  rw [z,map_zero] at p
  exact lt_irrefl _ p

theorem short_tensor_return (X : C) (nz : ¬ IsZero X) :
    ∃ n : ℕ, 0 < n ∧ n ≤ Fintype.card (SimpleClass C) ∧
      ∃ f : 𝟙_ C ⟶ tensorPowerObject X n, f ≠ 0 := by
  obtain ⟨n,hn,le,h⟩ := (B).short_return (fusionClassBasis_unit k)
    (fusionObjectClass_nonneg k X) (fusionObjectClass_ne_zero k X nz)
  obtain ⟨f,hf⟩ := (tensorPower_coeff_iff k X _ n).mp h
  let e := fusionUnitClassRepIso (C := C) k
  exact ⟨n,hn,le,e.inv ≫ f,fun z => hf ((cancel_epi e.inv).mp (by rw [z,comp_zero]))⟩

/-- The positive tensor order for any nonzero object. -/
def tensorOrder (X : C) (nz : ¬ IsZero X) : ℕ :=
  Nat.find (short_tensor_return k X nz)

theorem tensorOrder_le_rank (X : C) (nz : ¬ IsZero X) :
    tensorOrder k X nz ≤ Fintype.card (SimpleClass C) :=
  (Nat.find_spec (short_tensor_return k X nz)).2.1

theorem tensorOrder_spec (X : C) (nz : ¬ IsZero X) :
    IsLeast {n : ℕ | 0 < n ∧ ∃ f : 𝟙_ C ⟶ tensorPowerObject X n, f ≠ 0}
      (tensorOrder k X nz) := by
  have h := Nat.find_spec (short_tensor_return k X nz)
  refine ⟨⟨h.1,h.2.2⟩,?_⟩
  rintro m ⟨pos,hit⟩
  rcases le_total m (Fintype.card (SimpleClass C)) with le|le
  · exact Nat.find_min' (short_tensor_return k X nz) ⟨pos,le,hit⟩
  exact (tensorOrder_le_rank k X nz).trans le

theorem tensorOrder_eq_simple (X : C) [Simple X] (nz : ¬ IsZero X) :
    tensorOrder k X nz = simpleTensorOrder k X :=
  (tensorOrder_spec k X nz).unique (simpleTensorOrder_spec k X)

theorem simpleTensorOrder_le_rank (X : C) [Simple X] :
    simpleTensorOrder k X ≤ Fintype.card (SimpleClass C) := by
  rw [← tensorOrder_eq_simple k X (Simple.not_isZero X)]
  exact tensorOrder_le_rank k X _

theorem isTensorGenerator_iff_short_powers (X : C) (nz : ¬ IsZero X) :
    IsTensorGenerator X ↔ ∀ i : SimpleClass C, ∃ n : ℕ, 0 < n ∧
      n ≤ Fintype.card (SimpleClass C) ∧ ∃ f : i.rep ⟶ tensorPowerObject X n, f ≠ 0 := by
  rw [isTensorGenerator_iff_powerGenerates k,(B).powerGenerates_iff_short
    (fusionClassBasis_unit k) (fusionObjectClass_nonneg k X) (fusionObjectClass_ne_zero k X nz)]
  simp only [← tensorPower_coeff_iff]

theorem isTensorGenerator_iff_irreducible (X : C) (nz : ¬ IsZero X) :
    IsTensorGenerator X ↔
      (Algebra.leftMulMatrix (fusionClassBasis k) (fusionObjectClass k X)).IsIrreducible := by
  rw [isTensorGenerator_iff_powerGenerates k]
  exact (B).powerGenerates_iff_irreducible (fusionClassBasis_unit k)
    (fusionObjectClass_nonneg k X) (fusionObjectClass_ne_zero k X nz)

/-- Natale, Remark 3.3. A unique maximal proper fusion
subcategory guarantees a simple generator. -/
theorem exists_generator_of_unique_maximal
    (h : ∃! S : ClosedSimpleClasses k C, IsCoatom S) :
    ∃ X : C, Simple X ∧ IsTensorGenerator X := by
  let : Finite (ClosedSimpleClasses k C) :=
    Finite.of_injective (fun A => (A : Set (SimpleClass C))) SetLike.coe_injective
  obtain ⟨S,hS,uniq⟩ := h
  obtain ⟨i,hi⟩ : ∃ i, ¬ S.mem i := by
    by_contra! full
    exact hS.1 (top_unique (fun i _ => full i))
  refine ⟨i.rep,inferInstance,?_⟩
  change tensorSerreClosure (fun Y => Y = i.rep) = ⊤
  rw [← powerClasses.property_eq k]
  rcases eq_top_or_exists_le_coatom (powerClasses k i.rep) with eq | ⟨T,m,le⟩
  · rw [eq,ClosedSimpleClasses.property_top]
  rw [uniq T m] at le
  exact (hi (le (((powerClasses k i.rep).simple_rep i).mp (powerClasses.mem k i.rep)))).elim

attribute [local instance] ClosedSimpleClasses.fusionCategory

/-- Natale, Lemma 3.7. The images of the universal groups of singly generated
subcategories cover all degrees, with the chosen simple over that degree. -/
theorem exists_universalInclusion_preimage (g : fusionUniversalGradingGroup k C) :
    ∃ i : SimpleClass C, (fusionUniversalGrading k C).degree i = g ∧
      let S := powerClasses k i.rep
      let := SimpleClass.fintype k S.Category
      g ∈ Set.range S.universalInclusion := by
  obtain ⟨i,rfl⟩ := fusionUniversalGrading_faithful k C g
  refine ⟨i,rfl,?_⟩
  let S := powerClasses k i.rep
  let := SimpleClass.fintype k S.Category
  have hi : S.mem i := (S.simple_rep _).mp (powerClasses.mem k i.rep)
  let j := S.simpleEquiv.symm ⟨i,hi⟩
  refine ⟨_,(S.universalInclusion_degree j).trans ?_⟩
  rw [show S.simpleEquiv j = _ from S.simpleEquiv.apply_symm_apply ⟨i,hi⟩]

end CatLib
