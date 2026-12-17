/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:41:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalSymmetryWeights
public import CatLib.TensorCategory.Crossed.Support

/-! # The chain of local, generated-adjoint and ambient adjoint subcategories (§1.1) -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalChain
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

set_option synthInstance.maxSize 4096
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

theorem local_le_generated (X : C) : localSubcategory X ≤ generated X :=
  let p := generated_tensor X
  generated_le p (p.tensor (mem_generated X) (p.dual (mem_generated X)).2)

/-- Belonging to the local part is equivalent to generating no more than it.
This equivalence also holds for nonsimple objects. -/
theorem mem_local_iff (X : C) : localSubcategory X X ↔ localSubcategory X = generated X :=
  ⟨fun hx => le_antisymm (local_le_generated X) (generated_le (local_tensor X) hx),
    fun h => h.symm ▸ mem_generated X⟩

theorem local_inclusions (X : C) [Simple X] :
    localSubcategory X ≤ adjointSubcategory (generated X) ∧
    adjointSubcategory (generated X) ≤ adjointSubcategory (⊤ : ObjectProperty C) ∧
    adjointSubcategory (⊤ : ObjectProperty C) ≤ ⊤ :=
  ⟨local_le_adjoint X,adjointSubcategory_mono le_top,le_top⟩

variable [Fintype (SimpleClass C)]

/-- The adjoint part of S, viewed on the ambient simple labels. No braiding
is needed to form this based subring. -/
def adjointClasses (S : ClosedSimpleClasses ℂ C) : ClosedSimpleClasses ℂ C :=
  let B := fusionBasedRingData (C := C) ℂ
  ClosedSimpleClasses.generated ℂ {l | ∃ i, S.mem i ∧ B.coeff i (B.dual i) l ≠ 0}

theorem adjointClasses_property (S : ClosedSimpleClasses ℂ C) :
    (adjointClasses S).property = adjointSubcategory S.property :=
  (adjointSubcategory_support ℂ S.mem).symm

theorem adjointClasses_mono : Monotone (adjointClasses (C := C)) := by
  intro A B h
  rw [← ClosedSimpleClasses.property_le_iff,adjointClasses_property,adjointClasses_property]
  exact adjointSubcategory_mono ((ClosedSimpleClasses.property_le_iff ..).mpr h)

theorem adjointClasses_le (S : ClosedSimpleClasses ℂ C) : adjointClasses S ≤ S := by
  rw [← ClosedSimpleClasses.property_le_iff,adjointClasses_property]
  intro A ha
  apply ha _ S.isTensor (S.isTensor.serre ℂ)
  rintro Y ⟨Z,hz,_,⟨e⟩⟩
  exact S.isTensor.of_iso e.symm (S.isTensor.tensor hz (S.isTensor.dual hz).2)

variable (C) in
/-- The adjoint part of C, as a fusion subcategory. -/
def ambientAdjoint := adjointClasses (⊤ : ClosedSimpleClasses ℂ C)

theorem ambientAdjoint_property :
    (ambientAdjoint C).property = adjointSubcategory (⊤ : ObjectProperty C) := by
  rw [ambientAdjoint,adjointClasses_property,ClosedSimpleClasses.property_top]

theorem ambientAdjoint_eq_neutral :
    ambientAdjoint C = (fusionUniversalGrading ℂ C).neutralClasses := by
  have h : (ambientAdjoint C).property = (fusionUniversalGrading ℂ C).neutralClasses.property :=
    ambientAdjoint_property.trans (fusionUniversalGrading_neutral ℂ C).symm
  exact le_antisymm ((ClosedSimpleClasses.property_le_iff ..).mp h.le)
    ((ClosedSimpleClasses.property_le_iff ..).mp h.ge)

theorem localClasses_inclusions (X : C) [Simple X] :
    localClasses X ≤ adjointClasses (Local.generated X) ∧
    adjointClasses (Local.generated X) ≤ ambientAdjoint C ∧
    ambientAdjoint C ≤ ⊤ := by
  refine ⟨?_,adjointClasses_mono le_top,le_top⟩
  rw [← ClosedSimpleClasses.property_le_iff,localClasses,Local.generated_property,
    adjointClasses_property,Local.generated_property]
  exact local_le_adjoint X

omit [Fintype (SimpleClass C)] in
theorem mem_localClasses_iff (X : C) :
    (localClasses X).property X ↔ localClasses X = Local.generated X := by
  constructor
  · intro h
    have e : (localClasses X).property = (Local.generated X).property := by
      rw [localClasses,Local.generated_property,Local.generated_property]
      rw [localClasses,Local.generated_property] at h
      exact (mem_local_iff X).mp h
    exact le_antisymm ((ClosedSimpleClasses.property_le_iff ..).mp e.le)
      ((ClosedSimpleClasses.property_le_iff ..).mp e.ge)
  · rintro h
    rw [h]
    exact Local.mem_generated X

end CatLib.Frobenius.LocalChain
