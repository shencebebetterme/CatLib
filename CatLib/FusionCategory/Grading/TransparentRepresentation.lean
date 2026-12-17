/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:41:40 +08:00
-/
module

public import CatLib.FusionCategory.Grading.NilpotentPrime

/-! # Removing a proper Tannakian factor of the Müger center -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe w
variable {k : Type w} {C : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C
variable (nil : IsNilpotentFusion C)
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) k
attribute [local instance] fusionCategory
local notation "oneLabel" => fusionUnitClass (C := C) k
local notation "γ" => fusionUniversalGrading k C
local notation "D" => FusionGrading.neutralClasses (fusionUniversalGrading k C)
local notation "U" => fusionUniversalGradingGroup k C
open FiniteGroupRepresentations
set_option maxHeartbeats 1000000

include nil in
theorem exists_transparent_representation (Q : Sub) (central : Q ≤ (⊤ : Sub).centralizer)
    (large : 1 < Q.natOrder) (comp : ¬ Q.natOrder.Prime) :
    ∃ (G : Type w) (_ : Group G) (_ : Fintype G),
      1 < Nat.card G ∧ Nat.card G < Q.natOrder ∧ Nat.card G ∣ Q.natOrder ∧
      ∃ (F : FDRep k G ⥤ C) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear k)
        (_ : F.Full) (_ : F.Faithful), ∀ V X, Centralizes X (F.obj V) := by
  let := Q.symmetryOfTransparent central
  let := SimpleClass.fintype k Q.Category
  let := BraidedFusionCategory.ofExisting k Q.Category
  have nilQ := nilpotent_subcategory nil Q
  have e : (⊤ : ClosedSimpleClasses k Q.Category).natOrder = Q.natOrder := by
    rw [natOrder,fpDim_top]
    rfl
  obtain ⟨S,tan,lo,hi⟩ := exists_proper_tannakian (k := k) nilQ
    (by rwa [e]) (by rwa [e])
  obtain ⟨G,group,finite,⟨E⟩⟩ := (isTannakian_iff_exists_fdRep k S.Category).mp tan
  let := Fintype.ofFinite G
  let : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let := symmetricFusionStructure k G
  have card : Nat.card G = S.natOrder := by
    apply Nat.cast_injective (R := ℝ)
    rw [natOrder_cast nilQ,fpDim,fusionGlobalFPDim_equivalence k E.equiv,
      FiniteGroupRepresentations.globalFPDim]
  rw [e] at hi
  have dvd := natOrder_dvd nilQ (le_top : S ≤ ⊤)
  rw [e] at dvd
  let F := E.symm.equiv.functor ⋙ S.property.ι ⋙ Q.property.ι
  refine ⟨G,group,inferInstance,by rwa [card],by rwa [card],by rwa [card],
    F,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,?_⟩
  intro V X
  have h := (property_le_iff ..).mpr central (F.obj V) (E.symm.equiv.functor.obj V).obj.property
  rw [centralizer,centralizerClasses_property,property_top] at h
  exact (h X True.intro).symm

end CatLib.ClosedSimpleClasses
