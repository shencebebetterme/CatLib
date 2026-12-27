/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:19:58 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.Restriction
public import CatLib.Models.SlTwo.SU2
public import CatLib.Models.SlTwo.EvenFusion
public import CatLib.FusionCategory.Grading.Adjoint

/-! # The adjoint fusion subcategory of SU(2) at arbitrary level -/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2
open CategoryTheory MonoidalCategory MonoidalPreadditive
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable (k : ℕ)
local instance numbered : Fintype (SimpleClass (SU2 k)) := Fintype.ofEquiv _ (labels k)
local notation "B" => fusionBasedRingData (C := SU2 k) ℂ

def adjoint : ClosedSimpleClasses ℂ (SU2 k) :=
  ClosedSimpleClasses.generated ℂ {l | ∃ i ∈ (Set.univ : Set (SimpleClass (SU2 k))),
    (B).coeff i ((B).dual i) l ≠ 0}

theorem adjoint_property :
    (adjoint k).property = adjointSubcategory (⊤ : ObjectProperty (SU2 k)) := by
  have t : simpleSupport (Set.univ : Set (SimpleClass (SU2 k))) = ⊤ := by
    ext X
    exact iff_of_true (fun _ _ => Set.mem_univ _) trivial
  rw [← t]
  exact (adjointSubcategory_support ℂ (C := SU2 k) Set.univ).symm

theorem label_zero : labels k 0 = fusionUnitClass ℂ := by
  rfl

theorem label_multiplicity (a b c : Weight k) :
    fusionMultiplicity ℂ ((labels k) a).rep ((labels k) b).rep ((labels k) c).rep =
      fusion k a b c := by
  change categoryTable ℂ (data k).labels a b c = _
  rw [(data k).categoryTable_eq]

theorem label_dual (a : Weight k) :
    fusionDualClass ℂ (labels k a) = labels k a := by
  have h := fusionMultiplicity_unit ℂ (labels k a) (labels k a)
  rw [← label_zero,label_multiplicity,fusion_zero_out,ite_eq_left rfl] at h
  split at h
  · exact (by assumption : labels k a = fusionDualClass ℂ (labels k a)).symm
  · norm_num at h

theorem label_coeff (a b c : Weight k) :
    (B).coeff (labels k a) (labels k b) (labels k c) = fusion k a b c := by
  change (fusionClassBasis ℂ).repr (fusionClassBasis ℂ _ * fusionClassBasis ℂ _) _ = _
  rw [fusionClassBasis_mul_coeff,label_multiplicity]

private theorem even_of_mem (i : SimpleClass (SU2 k)) (h : (adjoint k).mem i) :
    Even ((labels k).symm i).val := by
  change (B).Generated _ i at h
  induction h with
  | @of_mem i h =>
    obtain ⟨x,_,e⟩ := h
    obtain ⟨a,rfl⟩ := (labels k).surjective x
    obtain ⟨b,rfl⟩ := (labels k).surjective i
    change (B).coeff _ (fusionDualClass ℂ (labels k a)) _ ≠ 0 at e
    rw [label_dual,label_coeff,Nat.cast_ne_zero] at e
    rw [Equiv.symm_apply_apply,Nat.even_iff]
    unfold fusion fusionCoeff at e
    split at e
    · rename_i ht
      rw [Nat.even_iff] at ht
      omega
    · contradiction
  | @unit i h =>
    change (fusionClassBasis ℂ).repr 1 i ≠ 0 at h
    rw [← fusionClassBasis_unit ℂ,Module.Basis.repr_self,Finsupp.single_apply] at h
    obtain rfl : fusionUnitClass ℂ = i := by split at h <;> simp_all
    rw [← label_zero,Equiv.symm_apply_apply]
    exact ⟨0,rfl⟩
  | @dual i _ ih =>
    obtain ⟨a,rfl⟩ := (labels k).surjective i
    change Even ((labels k).symm (fusionDualClass ℂ (labels k a))).val
    rw [label_dual]
    exact ih
  | @mul i j l _ _ h hi hj =>
    obtain ⟨a,rfl⟩ := (labels k).surjective i
    obtain ⟨b,rfl⟩ := (labels k).surjective j
    obtain ⟨c,rfl⟩ := (labels k).surjective l
    rw [label_coeff,Nat.cast_ne_zero] at h
    simp only [Equiv.symm_apply_apply] at hi hj ⊢
    exact even_output hi hj h

/-- Every even simple occurs already in a single square. -/
theorem adjoint_iff (a : Weight k) : (adjoint k).mem (labels k a) ↔ Even a.val := by
  constructor
  · intro h
    simpa using even_of_mem k _ h
  · rintro ⟨j,hj⟩
    let b : Weight k := ⟨j,by omega⟩
    refine .of_mem ⟨labels k b,Set.mem_univ _,?_⟩
    change (B).coeff _ (fusionDualClass ℂ (labels k b)) _ ≠ 0
    rw [label_dual,label_coeff,Nat.cast_ne_zero]
    unfold fusion fusionCoeff
    rw [ite_eq_left]
    · decide
    · simp only [b,Nat.even_iff]
      omega


/-- The actual fusion category on the even simple labels. -/
abbrev EvenPart := (adjoint k).Category

instance evenFusion : FusionCategory ℂ (EvenPart k) := (adjoint k).fusionCategory

instance evenBraiding : BraidedCategory (EvenPart k) :=
  (adjoint k).property.fullBraidedSubcategory

theorem adjoint_indices (a : Weight k) :
    (adjoint k).mem (labels k a) ↔ a ∈ Finset.univ.map (evenWeight k) :=
  (adjoint_iff k a).trans mem_evenWeight_image.symm

def evenLabels : Fin (k / 2 + 1) ≃ SimpleClass (EvenPart k) :=
  (adjoint k).restrictedLabels (labels k) (evenWeight k) (adjoint_indices k)

theorem evenLabels_val (j : Fin (k / 2 + 1)) :
    ((adjoint k).simpleEquiv (evenLabels k j)).val = labels k (evenWeight k j) :=
  (adjoint k).restrictedLabels_val _ _ _ j

theorem evenLabels_zero : evenLabels k 0 = fusionUnitClass ℂ := by
  apply (adjoint k).simpleEquiv.injective
  apply Subtype.ext
  rw [evenLabels_val,(adjoint k).unit_label]
  exact label_zero k

theorem even_categoryTable : categoryTable ℂ (evenLabels k) = evenTable k := by
  rw [evenLabels,ClosedSimpleClasses.categoryTable_restrictedLabels]
  exact congrArg (fun t : FusionTable (k+1) => t.restrict (evenWeight k)) (data k).categoryTable_eq

end CatLib.SlTwo.SU2
